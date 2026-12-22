import HigherReconstruction.DiagonalSelectedTwMidFlow
import HigherReconstruction.ContactBarTriangular

/-! The midpoint in the torsor of gauges. The reflection acts on the
actual bar space, not by averaging the differential or the MC path. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.BarLog.Middle
open Polynomial
open scoped TensorProduct
variable {k V Z : Type*} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup Z] [Module k Z]
set_option maxHeartbeats 1200000


variable (G T σ : Module.End k V)

theorem mirror (e : σ * σ = 1) (inj : Function.Injective G)
    (b : G * T = σ * G * σ) : T * σ * T = σ := by
  have a : G * (T * σ * T) = G * σ := by
    calc
      _ = (σ * G * σ) * σ * T := by rw [← b]; simp only [mul_assoc]
      _ = σ * (G * T) := by rw [mul_assoc (σ * G),e,mul_one,mul_assoc]
      _ = _ := by rw [b,← mul_assoc,← mul_assoc,e,one_mul]
  apply LinearMap.ext
  intro x
  exact inj (LinearMap.congr_fun a x)

theorem mirror_nat (a : T * σ * T = σ) (m : ℕ) : T^m * σ * T^m = σ := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      _ = T * (T^m * σ * T^m) * T := by
        calc
          _ = (T * T^m) * σ * (T^m * T) :=
            congrArg₂ (fun l r => l * σ * r) (pow_succ' T m) (pow_succ T m)
          _ = _ := by simp only [mul_assoc]
      _ = σ := by rw [ih,a]

variable [CharZero k] (N : LocallyNilpotent (T-1))

theorem mirror_all (a : T * σ * T = σ) (t : k) :
    flow T N t * σ * flow T N t = σ := by
  apply LinearMap.ext
  intro x
  refine (comp_curve T N ((local_curve T N x).map σ)).ext (.const (σ x)) ?_ t
  intro m
  rw [natural]
  exact LinearMap.congr_fun (mirror_nat T σ a m) x

theorem symmetric (e : σ * σ = 1) (inj : Function.Injective G)
    (b : G * T = σ * G * σ) : G * mid T N * σ = σ * (G * mid T N) := by
  have c : mid T N * σ * mid T N = σ :=
    mirror_all T σ N (mirror G T σ e inj b) _
  calc
    _ = (G * T) * (σ * mid T N) := by
      calc
        _ = G * mid T N * (mid T N * σ * mid T N) := by rw [c]
        _ = G * (mid T N * mid T N) * (σ * mid T N) := by simp only [mul_assoc]
        _ = _ := by rw [mid_square]
    _ = σ * (G * mid T N) := by
      rw [b,mul_assoc (σ * G),← mul_assoc σ σ,e,one_mul,mul_assoc]

#print axioms mirror
#print axioms mirror_all
#print axioms symmetric
end HigherReconstruction.ContactFormal.BarLog.Middle
end

/-! Coalgebra, inverse, and pointwise-stationary subspaces are preserved
by the same polynomial interpolant, not by formal substitution on an
infinite tensor product. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.BarLog.Middle
open Polynomial
open scoped TensorProduct
variable {k V Z : Type*} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup Z] [Module k Z]
set_option maxHeartbeats 1200000


variable [CharZero k] (T : Module.End k V) (N : LocallyNilpotent (T-1))

theorem tensor_curve (y : V ⊗[k] V) :
    Curve (fun t => TensorProduct.map (flow T N t) (flow T N t) y) := by
  induction y using TensorProduct.induction_on with
  | zero => simpa only [map_zero] using (Curve.const (k:=k) (0 : V ⊗[k] V))
  | tmul x y =>
    simpa only [TensorProduct.map_tmul] using (local_curve T N x).paired (local_curve T N y)
  | add x y hx hy => simpa only [map_add] using hx.add hy

theorem coprod (Δ : V →ₗ[k] V ⊗[k] V)
    (a : ∀ x, Δ (T x) = TensorProduct.map T T (Δ x)) (t : k) (x : V) :
    Δ (flow T N t x) = TensorProduct.map (flow T N t) (flow T N t) (Δ x) := by
  refine ((local_curve T N x).map Δ).ext (tensor_curve T N (Δ x)) ?_ t
  intro m
  rw [natural]
  exact natural_coalgebra_powers Δ T a m x

theorem fixes (x : V) (a : T x = x) (t : k) : flow T N t x = x := by
  refine (local_curve T N x).ext (.const x) ?_ t
  intro m
  rw [natural]
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ',Module.End.mul_apply,ih,a]

theorem affine {S : Submodule k V} (a : ∀ x ∈ S, T x ∈ S)
    (x : V) (hx : T x - x ∈ S) (t : k) : flow T N t x - x ∈ S := by
  have p : Curve (fun z => flow T N z x - x) := by
    simpa only [sub_eq_add_neg] using (local_curve T N x).add (.const (-x))
  refine p.subspace S ?_ t
  intro m
  rw [natural]
  induction m with
  | zero => rw [pow_zero,Module.End.one_apply,sub_self]; exact S.zero_mem
  | succ m ih =>
    rw [pow_succ',Module.End.mul_apply]
    have c := S.add_mem (a _ ih) hx
    rwa [map_sub,sub_add_sub_cancel] at c

theorem step (t : k) : flow T N (t+1) = flow T N t * T := by
  apply LinearMap.ext
  intro x
  have e : Curve (fun z => flow T N (z+1) x) := by
    have c : (fun z : k => flow T N ((X+1 : k[X]).eval z) x) =
        (fun z : k => flow T N (z+1) x) := by
      funext z
      rw [Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one]
    rw [← c]
    exact (local_curve T N x).clock (X+1)
  refine e.ext (local_curve T N (T x)) ?_ t
  intro m
  rw [← Nat.cast_succ,natural,natural,pow_succ,Module.End.mul_apply]

def undo : Module.End k V := flow T N (-1)

theorem undo_left : undo T N * T = 1 := by
  rw [undo,← step,neg_add_cancel]
  simpa using natural T N 0

theorem undo_right : T * undo T N = 1 := by
  rw [undo,← transport T N T rfl]
  exact undo_left T N

#print axioms coprod
#print axioms affine
#print axioms undo_left
#print axioms undo_right
end HigherReconstruction.ContactFormal.BarLog.Middle
end

/-! Flags are strict by length first and by total exterior order at the
same length. Thus powers and inverses do not lose a width. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.BarLog.Middle
open Polynomial
open scoped TensorProduct
variable {k V Z : Type*} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup Z] [Module k Z]
set_option maxHeartbeats 1200000


variable {B : Type*} (e : B → ℕ)
abbrev WS (k B : Type*) [Field k] := List B →₀ k

def lower (u v : List B) : Prop :=
  u.length < v.length ∨
    u.length = v.length ∧ exteriorTotal e v < exteriorTotal e u

def flag (k : Type*) [Field k] (v : List B) : Submodule k (WS k B) :=
  Finsupp.supported k k {u | lower e u v}

theorem drop_twice {u v w : List B} (a : lower e u v) (b : lower e v w) :
    lower e u w := by unfold lower at *; omega

variable {F G : Module.End k (WS k B)}

theorem flag_iff : Triangular (F-1) e ↔
    ∀ v, F (Finsupp.single v 1) - Finsupp.single v 1 ∈ flag e k v := by
  constructor
  · intro h v
    apply (Finsupp.mem_supported k _).mpr
    intro u hu
    exact h u v (Finsupp.mem_support_iff.mp hu)
  · intro h u v a
    exact (Finsupp.mem_supported k _).mp (h v) (Finsupp.mem_support_iff.mpr a)

theorem in_flag {u v : List B} (hu : lower e u v) :
    Finsupp.single u (1:k) ∈ flag e k v := by
  apply (Finsupp.mem_supported k _).mpr
  intro q hq
  have eq : q = u := Finset.mem_singleton.mp
    (Finsupp.support_single_subset (a:=u) (b:=(1:k)) hq)
  subst q
  exact hu

theorem keep (a : Triangular (F-1) e) (v : List B) (x : WS k B)
    (hx : x ∈ flag e k v) : F x ∈ flag e k v := by
  have cx : x = ∑ w ∈ x.support, x w • Finsupp.single w 1 := by
    conv_lhs => rw [← Finsupp.sum_single x]
    simp [Finsupp.sum,smul_eq_mul]
  rw [cx,map_sum]
  apply Submodule.sum_mem
  intro w hw
  rw [map_smul]
  apply Submodule.smul_mem
  have h : lower e w v := (Finsupp.mem_supported k x).mp hx hw
  have z : F (Finsupp.single w 1) - Finsupp.single w 1 ∈ flag e k v := by
    apply (Finsupp.mem_supported k _).mpr
    intro u hu
    exact drop_twice e ((Finsupp.mem_supported k _).mp ((flag_iff e).mp a w) hu) h
  simpa only [sub_add_cancel] using (flag e k v).add_mem z (in_flag e h)

theorem flag_mul (a : Triangular (F-1) e) (b : Triangular (G-1) e) :
    Triangular (F*G-1) e := by
  apply (flag_iff e).mpr
  intro v
  have c := (flag e k v).add_mem (keep e a v _ ((flag_iff e).mp b v))
    ((flag_iff e).mp a v)
  rw [map_sub,sub_add_sub_cancel] at c
  exact c

variable [CharZero k]

theorem flag_flow (a : Triangular (F-1) e) (N : LocallyNilpotent (F-1)) (t : k) :
    Triangular (flow F N t - 1) e := by
  apply (flag_iff e).mpr
  intro v
  exact affine F N (keep e a v) _ ((flag_iff e).mp a v) t

#print axioms keep
#print axioms flag_mul
#print axioms flag_flow
end HigherReconstruction.ContactFormal.BarLog.Middle
end
