import HigherReconstruction.DiagonalSelectedTwMidCurve
/-! Assemble the actual locally finite binomial family word by word.
Linearity, square and transport are interpolated; no choice of a
uniform nilpotence exponent is made. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.BarLog.Middle
open Polynomial
open scoped TensorProduct
variable {k V Z : Type*} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup Z] [Module k Z]
set_option maxHeartbeats 1200000


variable [CharZero k] (T : Module.End k V) (N : LocallyNilpotent (T-1))

def arc (t : k) (x : V) : V :=
  pathAt (T-1) (localBound (T-1) N x) t x

theorem arc_natural (m : ℕ) (x : V) : arc T N m x = (T^m) x := by
  unfold arc
  rw [path_nat_local _ _ m x (localBound_spec _ N x),show 1 + (T-1) = T by abel]

omit [CharZero k] in
theorem arc_curve (x : V) : Curve (fun t => arc T N t x) := by
  simp only [arc,pathAt,LinearMap.sum_apply,LinearMap.smul_apply]
  apply Curve.sum _ (fun j t => (binomial k j).eval t • ((T-1)^j) x)
  intro i
  exact Curve.times _ (.const _)

def flow (t : k) : Module.End k V where
  toFun := arc T N t
  map_add' x y := (arc_curve T N (x+y)).ext ((arc_curve T N x).add (arc_curve T N y))
    (fun m => by simp only [arc_natural,map_add]) t
  map_smul' c x := by
    change arc T N t (c • x) = c • arc T N t x
    have a : Curve (fun z => c • arc T N z x) := by
      simpa only [eval_C] using Curve.times (C c) (arc_curve T N x)
    exact (arc_curve T N (c • x)).ext a (fun m => by simp only [arc_natural,map_smul]) t

theorem natural (m : ℕ) : flow T N m = T^m :=
  LinearMap.ext (arc_natural T N m)

theorem local_curve (x : V) : Curve (fun t => flow T N t x) :=
  arc_curve T N x

theorem comp_curve {f : k → V} (c : Curve f) :
    Curve (fun t => flow T N t (f t)) :=
  c.run (F:=flow T N) (local_curve T N)

theorem square (t : k) : flow T N t * flow T N t = flow T N (t+t) := by
  apply LinearMap.ext
  intro x
  have a : Curve (fun z => flow T N (z+z) x) := by
    have e : (fun z : k => flow T N ((X+X : k[X]).eval z) x) =
        (fun z : k => flow T N (z+z) x) := by
      funext z
      rw [Polynomial.eval_add,Polynomial.eval_X]
    rw [← e]
    exact (local_curve T N x).clock (X+X)
  refine (comp_curve T N (local_curve T N x)).ext a ?_ t
  intro m
  rw [← Nat.cast_add,natural,natural,pow_add,Module.End.mul_apply]

def mid : Module.End k V := flow T N (2:k)⁻¹

theorem mid_square : mid T N * mid T N = T := by
  unfold mid
  rw [square,← two_mul,mul_inv_cancel₀ (NeZero.ne (2:k))]
  simpa using natural T N 1

theorem preserves {S : Submodule k V} (a : ∀ x ∈ S, T x ∈ S)
    (x : V) (hx : x ∈ S) (t : k) : flow T N t x ∈ S := by
  refine (local_curve T N x).subspace S ?_ t
  intro m
  rw [natural]
  induction m with
  | zero => simpa using hx
  | succ m ih =>
    rw [pow_succ',Module.End.mul_apply]
    exact a _ ih

theorem transport (b : Module.End k V) (a : T * b = b * T) (t : k) :
    flow T N t * b = b * flow T N t := by
  apply LinearMap.ext
  intro x
  refine (local_curve T N (b x)).ext ((local_curve T N x).map b) ?_ t
  intro m
  rw [natural]
  have c : Commute T b := a
  exact LinearMap.congr_fun (c.pow_left m).eq x

#print axioms natural
#print axioms mid_square
#print axioms preserves
#print axioms transport
end HigherReconstruction.ContactFormal.BarLog.Middle
end
