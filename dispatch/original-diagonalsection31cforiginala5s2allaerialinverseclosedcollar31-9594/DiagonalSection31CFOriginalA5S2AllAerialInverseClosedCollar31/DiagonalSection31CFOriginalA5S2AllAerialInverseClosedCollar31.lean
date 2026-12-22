import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialJointInverseOpen31
import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialJointEllipsoidClosure31
import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialFullClosureHeight31
import Mathlib.Tactic.Ring

/-! The actual inverse of the original all-aerial S₂ collar has
nonnegative radius throughout the sign-open part of the same ARRTW
closure. The full upper height is the inherited closed inequality;
the old outsider location fixes the sign of the horizontal gap.
This gives the continuous inverse candidate into the original
closed collar, without asserting that it inverts the collar. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration Topology

variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
variable (ha : 0 < F.aerials.card)
variable (y : (cfRealNearOuter31 F h).X (K:=ℝ))
variable (hAll : F.aerials = Finset.univ)

abbrev CF31A5AllAerialInversePatch31 (j : {j : Fin m // j ∉ F.grounds}) :=
  {w : cf31ARRTWOpenEllipsoidClosure31 b m //
    w.val ∈ cf31A5AllAerialJointInverseOpen31 F h ha y hAll j}

theorem cf31A5AllAerialJointInverse_memClosedCollar31
    (j : {j : Fin m // j ∉ F.grounds}) (w : cf31ARRTWOpenEllipsoidClosure31 b m)
    (hw : w.val ∈ cf31A5AllAerialJointInverseOpen31 F h ha y hAll j) :
    cf31A5AllAerialJointInverseCoordinates31 F ha j w.val ∈
      cf31A5AllAerialJointCommonClosedCollar31 F h ha y hAll := by
  let e : ℝ := (-1:ℝ)^F.before
  let H := cf31A5AllAerialInverseFullHeight31 (b:=b) (m:=m) w.val
  let D := cf31A5AllAerialInverseFullGap31 (b:=b) j.val w.val
  have hH : 0 ≤ H := cf31A5AllAerialFullFirstHeight_nonnegOnClosure31 w.val w.property
  have hS : w.val ∈ cf31A5AllAerialInverseSignRegion31 F ha j := hw.1
  have hD : D ≠ 0 := (cf31A5AllAerialInverseSignRegion_subsetDenominators31 F ha j hS).2
  have hpos : 0 < e*D := hS.2
  have hEq : (e * (H/D)) * (D*D) = e*D*H := by
    calc
      (e * (H/D)) * (D*D) = (e*((H/D)*D))*D := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hD,mul_right_comm e H D]
  refine ⟨hw.2,?_⟩
  change 0 ≤ e*(H/D)
  apply (mul_le_mul_iff_right₀ (mul_self_pos.mpr hD)).mp
  rw [mul_zero,mul_comm (D*D) (e*(H/D)),hEq]
  exact mul_nonneg hpos.le hH

def cf31A5AllAerialJointRecoverClosedCollar31
    (j : {j : Fin m // j ∉ F.grounds})
    (w : CF31A5AllAerialInversePatch31 F h ha y hAll j) :
    cf31A5AllAerialJointCommonClosedCollar31 F h ha y hAll :=
  ⟨cf31A5AllAerialJointInverseCoordinates31 F ha j w.val.val,
    cf31A5AllAerialJointInverse_memClosedCollar31 F h ha y hAll j w.val w.property⟩

theorem cf31A5AllAerialJointRecoverClosedCollar_continuous31
    (j : {j : Fin m // j ∉ F.grounds}) :
    Continuous (cf31A5AllAerialJointRecoverClosedCollar31 F h ha y hAll j) := by
  let E := CF31A5AllAerialInversePatch31 F h ha y hAll j
  let D := cf31A5AllAerialInverseDenominators31 F ha j
  let f := cf31A5AllAerialJointInverseCoordinates31 F ha j
  let g (w : E) : D :=
    ⟨w.val.val,cf31A5AllAerialInverseSignRegion_subsetDenominators31 F ha j w.property.1⟩
  have hBase : Continuous (fun w : E => w.val.val) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hg : Continuous g := hBase.subtype_mk (fun w =>
    cf31A5AllAerialInverseSignRegion_subsetDenominators31 F ha j w.property.1)
  have hf : Continuous (fun w : D => f w.val) :=
    continuousOn_iff_continuous_restrict.mp
      (cf31A5AllAerialJointInverseCoordinates_continuousOn31 F ha j)
  apply continuous_induced_rng.mpr
  exact hf.comp hg

#print axioms cf31A5AllAerialJointInverse_memClosedCollar31
#print axioms cf31A5AllAerialJointRecoverClosedCollar_continuous31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
