import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-! Tensor comparison for algebraic Ω₀, Ω₁ and the completed inverse systems. -/
noncomputable section
namespace HigherReconstruction.OddRoof.CompletedInterval
open scoped TensorProduct
open Finset
variable {k V U W : Type} [Field k]
  [AddCommGroup V] [Module k V] [AddCommGroup U] [Module k U] [AddCommGroup W] [Module k W]
set_option maxHeartbeats 1200000

section
/-! Polynomial interval coefficient transport. No finite basis of V is used. -/


def polynomial (k : Type) [Field k] : Polynomial k ≃ₗ[k] (ℕ →₀ k) :=
  Polynomial.toFinsuppIsoLinear k

def expand (k V : Type) [Field k] [AddCommGroup V] [Module k V] :
    V ⊗[k] Polynomial k ≃ₗ[k] (ℕ →₀ V) :=
  TensorProduct.congr (LinearEquiv.refl k V) (polynomial k) ≪≫ₗ
    TensorProduct.finsuppScalarRight k V ℕ

theorem pure (v : V) (p : Polynomial k) (n : ℕ) :
    expand k V (v ⊗ₜ[k] p) n = p.coeff n • v := by
  rw [expand,LinearEquiv.trans_apply,TensorProduct.congr_tmul,
    TensorProduct.finsuppScalarRight_apply_tmul_apply]
  rfl

theorem natural (f : V →ₗ[k] U) (x : V ⊗[k] Polynomial k) (n : ℕ) :
    expand k U (f.rTensor (Polynomial k) x) n = f (expand k V x n) := by
  induction x with
  | zero => simp
  | tmul v p => simp [pure]
  | add x y hx hy => simp [hx,hy]

theorem derivative (x : V ⊗[k] Polynomial k) (n : ℕ) :
    expand k V (Polynomial.derivative.lTensor V x) n = ((n:k)+1) • expand k V x (n+1) := by
  induction x with
  | zero => simp
  | tmul v p => rw [LinearMap.lTensor_tmul,pure,pure,Polynomial.coeff_derivative,mul_comm,mul_smul]
  | add x y hx hy => simp [hx,hy,smul_add]

def ev (a : k) : V ⊗[k] Polynomial k →ₗ[k] V :=
  (TensorProduct.rid k V).toLinearMap.comp ((Polynomial.aeval a).toLinearMap.lTensor V)

theorem ev_pure (a : k) (v : V) (p : Polynomial k) :
    ev a (v ⊗ₜ[k] p) = p.eval a • v := by simp [ev]

theorem zero (x : V ⊗[k] Polynomial k) : ev (0:k) x = expand k V x 0 := by
  induction x with
  | zero => simp
  | tmul v p => rw [ev_pure,pure,Polynomial.coeff_zero_eq_eval_zero]
  | add _ _ hx hy => simp [hx,hy]

def total (k V : Type) [Field k] [AddCommGroup V] [Module k V] : (ℕ →₀ V) →ₗ[k] V :=
  Finsupp.lsum k (fun _ => LinearMap.id)

theorem total_apply (x : ℕ →₀ V) : total k V x = ∑ i ∈ x.support, x i := rfl

theorem one_pure (v : V) (p : Polynomial k) :
    ev (1:k) (v ⊗ₜ[k] p) = total k V (expand k V (v ⊗ₜ[k] p)) := by
  let q := expand k V (v ⊗ₜ[k] p)
  have h : q.support ⊆ p.support := by
    intro i hi
    apply Polynomial.mem_support_iff.mpr
    intro e
    exact Finsupp.mem_support_iff.mp hi (by rw [show q i = p.coeff i • v from pure v p i,e,zero_smul])
  rw [ev_pure,total_apply,sum_subset h (fun i _ hn => Finsupp.notMem_support_iff.mp hn),
    Polynomial.eval_eq_sum,Polynomial.sum,sum_smul]
  simp only [one_pow,mul_one,pure,q]

theorem one (x : V ⊗[k] Polynomial k) : ev (1:k) x = total k V (expand k V x) := by
  induction x with
  | zero => simp
  | tmul v p => exact one_pure v p
  | add _ _ hx hy => simp [hx,hy]

def bracket (B : V →ₗ[k] U →ₗ[k] W) :
    (V ⊗[k] Polynomial k) →ₗ[k] (U ⊗[k] Polynomial k) →ₗ[k] W ⊗[k] Polynomial k :=
  TensorProduct.lift ((TensorProduct.mapBilinear k U (Polynomial k) W (Polynomial k)).compl₁₂ B
    (LinearMap.mul k (Polynomial k)))

theorem bracket_pure (B : V →ₗ[k] U →ₗ[k] W) (v : V) (u : U) (p q : Polynomial k) :
    bracket B (v ⊗ₜ[k] p) (u ⊗ₜ[k] q) = B v u ⊗ₜ[k] (p*q) := by
  rw [bracket,TensorProduct.lift.tmul,LinearMap.compl₁₂_apply,TensorProduct.mapBilinear_apply,
    TensorProduct.map_tmul]
  rfl

theorem convolution (B : V →ₗ[k] U →ₗ[k] W) (x : V ⊗[k] Polynomial k)
    (y : U ⊗[k] Polynomial k) (n : ℕ) :
    expand k W (bracket B x y) n =
      ∑ t ∈ antidiagonal n, B (expand k V x t.1) (expand k U y t.2) := by
  induction x with
  | zero => simp
  | add _ _ hx hy => simp only [map_add,LinearMap.add_apply,Finsupp.add_apply,hx,hy,sum_add_distrib]
  | tmul v p =>
    induction y with
    | zero => simp
    | add _ _ hx hy => simp only [map_add,Finsupp.add_apply,hx,hy,sum_add_distrib]
    | tmul u q =>
      rw [bracket_pure,pure,Polynomial.coeff_mul,sum_smul]
      apply sum_congr rfl
      intro t _
      rw [pure,pure,map_smul B,LinearMap.smul_apply,map_smul,mul_smul]

#print axioms one
#print axioms bracket_pure
#print axioms convolution
#print axioms pure
#print axioms natural
#print axioms derivative
#print axioms zero
end


section
/-! Completed forms are the projective limit of algebraic tensors with
the **entire** polynomial ring at each filtration quotient. -/


variable (G : ℕ → Type) [∀ m, AddCommGroup (G m)] [∀ m, Module k (G m)]
    (down : ∀ m b, m ≤ b → (G b →ₗ[k] G m))

abbrev Completed :=
  {x : (m : ℕ) → G m ⊗[k] Polynomial k // ∀ m b (h : m ≤ b),
    (down m b h).rTensor (Polynomial k) (x b) = x m}

abbrev Windows :=
  {x : (m : ℕ) → (ℕ →₀ G m) // ∀ n m b (h : m ≤ b), down m b h (x b n) = x m n}

def projective : Completed G down ≃ Windows G down where
  toFun x := ⟨fun m => expand k (G m) (x.val m),by
    intro n m b h
    change down m b h (expand k (G b) (x.val b) n) = expand k (G m) (x.val m) n
    rw [← natural,x.property m b h]⟩
  invFun y := ⟨fun m => (expand k (G m)).symm (y.val m),by
    intro m b h
    apply (expand k (G m)).injective
    apply Finsupp.ext
    intro n
    simp only [natural,LinearEquiv.apply_symm_apply,y.property n m b h]⟩
  left_inv x := Subtype.ext (funext fun _ => LinearEquiv.symm_apply_apply _ _)
  right_inv y := Subtype.ext (funext fun _ => LinearEquiv.apply_symm_apply _ _)

theorem projective_at (x : Completed G down) (m : ℕ) :
    (projective G down x).val m = expand k (G m) (x.val m) := rfl

theorem face_zero (x : Completed G down) (m : ℕ) :
    ev (0:k) (x.val m) = (projective G down x).val m 0 := zero _

theorem face_one (x : Completed G down) (m : ℕ) :
    ev (1:k) (x.val m) = ∑ n ∈ ((projective G down x).val m).support,
      (projective G down x).val m n := one _

theorem diff_at (x : Completed G down) (m n : ℕ) :
    expand k (G m) (Polynomial.derivative.lTensor (G m) (x.val m)) n =
      ((n:k)+1) • (projective G down x).val m (n+1) := derivative _ _

#print axioms projective
#print axioms face_zero
#print axioms face_one
#print axioms diff_at
end


section
/-! A single finite weight quotient of the polynomial-form MC equations.
The mixed sign is the prior Shift.Forms sign, dt on the left. -/


variable (d₀ : U →ₗ[k] V) (d₁ : V →ₗ[k] W)
    (b₁₀ : V →ₗ[k] U →ₗ[k] V) (b₁₁ : V →ₗ[k] V →ₗ[k] W)
    (u v : V) (x : V ⊗[k] Polynomial k) (y : U ⊗[k] Polynomial k)

structure Equations : Prop where
  start : ev (0:k) x = u
  finish : ev (1:k) x = v
  curvature : d₁.rTensor (Polynomial k) x + (2:k)⁻¹ • bracket b₁₁ x x = 0
  evolution : Polynomial.derivative.lTensor V x =
    d₀.rTensor (Polynomial k) y + bracket b₁₀ x y

def row (B : V →ₗ[k] U →ₗ[k] W) (a : ℕ →₀ V) (b : ℕ →₀ U) (n : ℕ) :=
  ∑ t ∈ antidiagonal n, B (a t.1) (b t.2)

theorem row_range (B : V →ₗ[k] U →ₗ[k] W) (a : ℕ →₀ V) (b : ℕ →₀ U) (n : ℕ) :
    row B a b n = ∑ i ∈ range (n+1), B (a i) (b (n-i)) :=
  Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk (fun t => B (a t.1) (b t.2)) n

theorem row_swap (B : V →ₗ[k] U →ₗ[k] W) (a : ℕ →₀ V) (b : ℕ →₀ U) (n : ℕ) :
    row B a b n = ∑ t ∈ antidiagonal n, B (a t.2) (b t.1) :=
  Finset.Nat.sum_antidiagonal_swap (n:=n) (f:=fun t => B (a t.2) (b t.1))

theorem detect (a b : V ⊗[k] Polynomial k) :
    a = b ↔ ∀ n, expand k V a n = expand k V b n :=
  ⟨fun e n => by rw [e],fun e => (expand k V).injective (Finsupp.ext e)⟩

theorem coefficient_iff :
    Equations d₀ d₁ b₁₀ b₁₁ u v x y ↔
      expand k V x 0 = u ∧ total k V (expand k V x) = v ∧
      (∀ n, d₁ (expand k V x n) + (2:k)⁻¹ • row b₁₁ (expand k V x) (expand k V x) n = 0) ∧
      (∀ n : ℕ, ((n:k)+1) • expand k V x (n+1) =
         d₀ (expand k U y n) + row b₁₀ (expand k V x) (expand k U y) n) := by
  have hc := detect (d₁.rTensor (Polynomial k) x + (2:k)⁻¹ • bracket b₁₁ x x) 0
  have he := detect (Polynomial.derivative.lTensor V x)
    (d₀.rTensor (Polynomial k) y + bracket b₁₀ x y)
  simp only [map_add,map_smul,map_zero,Finsupp.add_apply,Finsupp.smul_apply,Finsupp.zero_apply,
    natural,derivative,convolution] at hc he
  rw [← zero,← one]
  exact ⟨fun e => ⟨e.start,e.finish,hc.mp e.curvature,he.mp e.evolution⟩,
    fun e => ⟨e.1,e.2.1,hc.mpr e.2.2.1,he.mpr e.2.2.2⟩⟩

#print axioms row_range
#print axioms row_swap
#print axioms coefficient_iff
end


section
/-! The completed tensor with Ω₀=k cancels the scalar factor at all
quotients. This is the degreewise completed, not algebraic, argument. -/


theorem right_natural (f : V →ₗ[k] U) (x : V ⊗[k] k) :
    TensorProduct.rid k U (f.rTensor k x) = f (TensorProduct.rid k V x) := by
  induction x with
  | zero => simp
  | tmul v t => simp
  | add _ _ hx hy => simp [hx,hy]

variable (G : ℕ → Type) [∀ m, AddCommGroup (G m)] [∀ m, Module k (G m)]
    (down : ∀ m b, m ≤ b → (G b →ₗ[k] G m))

abbrev Fibre :=
  {x : (m : ℕ) → G m ⊗[k] k // ∀ m b (h : m ≤ b), (down m b h).rTensor k (x b) = x m}

abbrev FibreValues :=
  {x : (m : ℕ) → G m // ∀ m b (h : m ≤ b), down m b h (x b) = x m}

def scalar : Fibre G down ≃ FibreValues G down where
  toFun x := ⟨fun m => TensorProduct.rid k _ (x.val m),by
    intro m b h
    exact (right_natural (down m b h) (x.val b)).symm.trans
      (congrArg (TensorProduct.rid k _) (x.property m b h))⟩
  invFun y := ⟨fun m => (TensorProduct.rid k _).symm (y.val m),by
    intro m b h
    apply (TensorProduct.rid k _).injective
    rw [right_natural,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,y.property m b h]⟩
  left_inv x := Subtype.ext (funext fun _ => LinearEquiv.symm_apply_apply _ _)
  right_inv y := Subtype.ext (funext fun _ => LinearEquiv.apply_symm_apply _ _)

theorem scalar_at (x : Fibre G down) (m : ℕ) :
    (scalar G down x).val m = TensorProduct.rid k _ (x.val m) := rfl

#print axioms scalar
#print axioms scalar_at
end
end HigherReconstruction.OddRoof.CompletedInterval
end

