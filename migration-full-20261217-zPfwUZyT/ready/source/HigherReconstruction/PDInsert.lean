import HigherReconstruction.PDNest

/-!
# Replacing h by e, in transposed coordinates

For a degree-zero coproduct Δ (the transpose of completed corner
multiplication), the insertion δ = (sign⊗1)Δ lands in A h B.
Both the shift and its anticommutation with d are proved here.
-/
noncomputable section
namespace HigherReconstruction.PCDual
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.PCTensor
open scoped TensorProduct
universe u
variable {k : Type u} [Field k] {V W Z : Type u}
  [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]
  [AddCommGroup Z] [Module k Z]

variable {X Y T : Type u}
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y] [AddCommGroup T] [Module k T]
variable {A : Discrete k V} {B : Discrete k W} {C : Discrete k Z}

variable {D : Discrete k X} {E : Discrete k Y} {L : Discrete k T}

structure Edge (A : Discrete k V) (B : Discrete k W) where
  e : V →ₗ[k] W
  shift : ∀ {n x}, x∈A.C n → e x∈B.C (n-1)
  anti : ∀ x, B.d (e x) + e (A.d x) = 0

namespace Edge
variable (f : Edge A B)

theorem sign (x : V) : B.sign (f.e x) = - f.e (A.sign x) := by
  refine A.generate (fun z => B.sign (f.e z) = - f.e (A.sign z)) (by simp)
    (fun _ _ p q => by simp only [map_add,p,q,neg_add]) ?_ x
  intro i z hz
  rcases le_or_gt i 0 with hi|hi
  · rw [B.sign_on (f.shift hz),Discrete.parity_pred k hi,A.sign_on hz,map_smul,neg_smul]
  · rw [A.nonpos hi hz];simp

theorem anti' (x : V) : B.d (f.e x) = -f.e (A.d x) := eq_neg_of_add_eq_zero_left (f.anti x)

theorem dual_shift {n : ℤ} {l : Dual k W} (h : l ∈ B.pc.C n) :
    transpose f.e l ∈ A.pc.C (n+1) := by
  intro m hm x hx
  exact h (m-1) (by omega) _ (f.shift hx)

theorem dual_anti (l : Dual k W) :
    A.pc.d (transpose f.e l) + transpose f.e (B.pc.d l) = 0 := by
  ext x
  change l (f.e (A.d x)) + l (B.d (f.e x)) = 0
  rw [f.anti',map_neg,add_neg_cancel]

def lead (A : Discrete k V) (B : Discrete k W) : Edge (A.tensor B) (A.join B) where
  e := TensorProduct.map A.sign LinearMap.id
  shift := by
    intro n z hz
    let U := (A.join B).C (n-1)
    refine A.tensor_induction B n (fun t _ => TensorProduct.map A.sign LinearMap.id t ∈ U)
      ?_ (by dsimp only;rw [map_zero];exact U.zero_mem)
      (fun _ _ _ _ p q => by dsimp only;rw [map_add];exact U.add_mem p q)
      (fun _ _ _ p => by dsimp only;rw [map_smul];exact U.smul_mem _ p) z hz
    intro i j x y hij hx hy _
    dsimp only
    rw [TensorProduct.map_tmul,LinearMap.id_apply]
    have q := A.join_mem B (A.sign_mem hx) hy
    rw [show i-1+j=n-1 by omega] at q
    exact q
  anti := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add]
      exact Eq.trans (by abel) ((congrArg₂ (·+·) hx hy).trans (add_zero _))
    | tmul x y =>
      rw [TensorProduct.map_tmul,LinearMap.id_apply,Discrete.join_d,Discrete.tensor_d,
        map_add,TensorProduct.map_tmul,TensorProduct.map_tmul,LinearMap.id_apply,
        LinearMap.id_apply,A.sign_d,TensorProduct.neg_tmul]
      abel

theorem lead_pure (x : V) (y : W) :
    (lead A B).e (x⊗ₜ[k]y) = A.sign x ⊗ₜ[k] y :=
  TensorProduct.map_tmul _ _ _ _

def insert (p : Arrow A (B.tensor C)) : Edge A (B.join C) where
  e := (lead B C).e.comp p.f
  shift hx := (lead B C).shift (p.graded hx)
  anti x := by
    rw [LinearMap.comp_apply,LinearMap.comp_apply,p.comm]
    exact (lead B C).anti _

theorem insert_apply (p : Arrow A (B.tensor C)) (x : V) :
    (insert p).e x = (lead B C).e (p.f x) := rfl

#print axioms insert
#print axioms dual_anti
end Edge
end HigherReconstruction.PCDual

