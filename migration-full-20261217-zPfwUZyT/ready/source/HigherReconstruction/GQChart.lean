import HigherReconstruction.GPDisk
import HigherReconstruction.D5GeoHyperplane
import HigherReconstruction.D5GeoDrop

/-!
# The literal time-zero morphism to the three-variable formal disk
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre
open Singular Chart
open MvPowerSeries (X C HasSubst substAlgHom)
universe u
variable {K : Type u} [Field K]
local notation "𝕋" => (X V.t : S K)
local notation "𝕏" => (X V.x : S K)
local notation "𝕐" => (X V.y : S K)
local notation "ℤz" => (X V.z : S K)
local notation "χ" => (X Axis.x : Ring3 K)
local notation "υ" => (X Axis.u : Ring3 K)
local notation "ζ" => (X Axis.z : Ring3 K)
set_option maxHeartbeats 1300000



def liftAxis : Axis → S K
  | .x => 𝕏
  | .u => 𝕐
  | .z => ℤz

theorem axisSub : HasSubst (liftAxis (K:=K)) := by
  apply MvPowerSeries.hasSubst_of_constantCoeff_zero
  intro i
  cases i <;> simp [liftAxis]

def lift : Ring3 K →ₐ[K] S K := substAlgHom axisSub

abbrev eval0 : S K →ₐ[K] Ring3 K := Surface.cut 0 0 0

theorem lift_X (i : Axis) : lift (K:=K) (X i) = liftAxis i :=
  MvPowerSeries.substAlgHom_X axisSub i

theorem eval_lift (x : Ring3 K) : eval0 (lift x) = x := by
  apply Chart.composed_id axisSub (Surface.hyper_subst 0 0 0)
  intro i
  change eval0 (liftAxis i) = _
  cases i <;> rw [liftAxis,eval0,Surface.cut_X,Surface.hyper]

theorem lift_eval (x : S K) : lift (eval0 x) = Local.drop V.t x := by
  apply Chart.composed (Surface.hyper_subst 0 0 0) axisSub (Local.erase_subst V.t)
  intro i
  change lift (Surface.hyper 0 0 0 i) = Local.erase V.t i
  cases i <;> simp [Surface.hyper,Local.erase,lift_X,liftAxis]

theorem at_t : eval0 𝕋 = 0 := by simp [eval0,Surface.cut_X,Surface.hyper]

def actual (K : Type u) [Field K] : Fibre.Disk K (S K) (Ring3 K) where
  φ := eval0
  t := X V.t
  inj := by
    letI : IsDomain (S K) := NoZeroDivisors.to_isDomain _
    exact fun _ _ e => mul_left_cancel₀ (Local.nonzero V.t) e
  onto := fun x => ⟨lift x,eval_lift x⟩
  ker x := by
    constructor
    · intro h
      obtain ⟨g,hg⟩ := Local.divide V.t x
      rw [←lift_eval,h,map_zero,sub_zero] at hg
      exact ⟨g,hg.symm⟩
    · rintro ⟨g,rfl⟩
      rw [map_mul,at_t,zero_mul]

#print axioms actual
#print axioms lift_eval

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre

