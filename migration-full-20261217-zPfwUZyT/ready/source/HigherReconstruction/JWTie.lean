import HigherReconstruction.JWAction
import HigherReconstruction.PeifferCechAction

/-!
The two denominator descriptions agree exactly at the level of equality of fractions.
Only the free reduced D is used for cancellation.
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CechSupport.Loc
open ResidueDual ResidueDual.Parameter
universe u
variable {k R D : Type u} [Field k] [CommRing R] [Ring D] [Algebra R D]
  [Algebra (O k) D] {ι : Type u} [Fintype ι] (b : Module.Basis ι (O k) D)
  {t : R} (e : algebraMap R D t = parameter k D)
set_option maxHeartbeats 450000
attribute [local instance 5] Cech.base

include e in
omit [Fintype ι] in
theorem scale (n : ℕ) (x : D) : t^n • x = (parameter k D)^n * x := by
  rw [Algebra.smul_def,map_pow,e]

include b e in
omit [Fintype ι] in
theorem regular (n : ℕ) : Function.Injective (fun x : D => t^n • x) := by
  intro x y h
  exact cancel_parameter b n ((scale e n x).symm.trans (h.trans (scale e n y)))

include b e in
theorem vanish (n : ℕ) (x : D) :
    layer t D n x = 0 ↔ slot (k:=k) n x = 0 := by
  rw [layer_zero t D n x (regular b e),slot_kernel b]
  exact exists_congr fun y => by rw [scale e]

include b e in
theorem same (n m : ℕ) (x y : D) :
    layer t D n x = layer t D m y ↔ slot (k:=k) n x = slot (k:=k) m y := by
  rw [←sub_eq_zero,←(show slot (k:=k) n x - slot (k:=k) m y = 0 ↔ _ from sub_eq_zero),sub_eq_add_neg,sub_eq_add_neg,
    ←map_neg,←map_neg,merge,slot_sum,vanish b e,scale e,scale e]

#print axioms scale
#print axioms regular
#print axioms vanish
#print axioms same
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CechSupport.Loc
