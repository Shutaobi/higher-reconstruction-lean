import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialUnqualifiedEllipsoidClosure31
import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialUnqualifiedInwardInverse31
import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialFullClosureHeight31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWOpenRangeRelativeDensity31
import Mathlib.Tactic.Ring
import Mathlib.Topology.Separation.Hausdorff

/-! The same two native readings recover an inward point of the
original dirty S₂ collar on the actual relative open patch.
Density in that very patch and its actual product topology extend
the right inverse over the zero normal. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration Topology

variable {b m : ℕ} {G : Codim b m} (F : RealFace G)
variable (ha : 0 < F.aerials.card) (hAll : F.aerials = Finset.univ)

abbrev CF31A5AllAerialUnqualifiedInversePatch31 (j : {j : Fin m // j ∉ F.grounds}) :=
  {w : cf31ARRTWOpenEllipsoidClosure31 b m //
    w.val ∈ cf31A5AllAerialUnqualifiedInverseOpen31 F ha hAll j}

theorem cf31A5AllAerialUnqualifiedInverse_memClosedCollar31
    (j : {j : Fin m // j ∉ F.grounds}) (w : cf31ARRTWOpenEllipsoidClosure31 b m)
    (hw : w.val ∈ cf31A5AllAerialUnqualifiedInverseOpen31 F ha hAll j) :
    cf31A5AllAerialJointInverseCoordinates31 F ha j w.val ∈
      cf31A5AllAerialUnqualifiedCommonClosedCollar31 F ha hAll := by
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

def cf31A5AllAerialUnqualifiedRecoverClosedCollar31
    (j : {j : Fin m // j ∉ F.grounds})
    (w : CF31A5AllAerialUnqualifiedInversePatch31 F ha hAll j) :
    cf31A5AllAerialUnqualifiedCommonClosedCollar31 F ha hAll :=
  ⟨cf31A5AllAerialJointInverseCoordinates31 F ha j w.val.val,
    cf31A5AllAerialUnqualifiedInverse_memClosedCollar31 F ha hAll j w.val w.property⟩

theorem cf31A5AllAerialUnqualifiedRecoverClosedCollar_continuous31
    (j : {j : Fin m // j ∉ F.grounds}) :
    Continuous (cf31A5AllAerialUnqualifiedRecoverClosedCollar31 F ha hAll j) := by
  let E := CF31A5AllAerialUnqualifiedInversePatch31 F ha hAll j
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

theorem cf31A5AllAerialUnqualifiedRecoverClosedCollar_rightInward31
    (hTwo : m-F.grounds.card+1 = 2) (j : {j : Fin m // j ∉ F.grounds})
    (w : CF31A5AllAerialUnqualifiedInversePatch31 F ha hAll j)
    (hw : w.val.val ∈ Set.range (cf31ARRTWOpenEllipsoid31 (b:=b) (m:=m))) :
    cf31A5AllAerialUnqualifiedEllipsoidClosure31 F ha hAll
      (cf31A5AllAerialUnqualifiedRecoverClosedCollar31 F ha hAll j w) = w.val := by
  obtain ⟨U,hU⟩ := hw
  let f := cf31A5AllAerialJointInverseCoordinates31 F ha j
  have e : f w.val.val = cf31A5AllAerialInwardOpenRead31 F ha U j :=
    (congrArg f hU.symm).trans rfl
  have hS : w.val.val ∈ cf31A5AllAerialInverseSignRegion31 F ha j := w.property.1
  have hgap : 0 < (-1:ℝ)^F.before * cf31A5AllAerialInverseFullGap31 (b:=b) j.val
      (cf31ARRTWOpenEllipsoid31 U) := by
    rw [hU]
    exact hS.2
  have ho : cf31A5AllAerialInwardOpenRead31 F ha U j ∈
      cf31A5AllAerialUnqualifiedCommonOpen31 F ha hAll := by
    rw [← e]
    exact w.property.2
  obtain ⟨z,hz,_hp,hprod⟩ :=
    cf31A5AllAerialUnqualifiedInwardInverse31 F ha hAll hTwo U j hgap ho
  have hForget : cf31A5AllAerialUnqualifiedCommonForgetNormalBound31 F ha hAll
      (cf31A5AllAerialUnqualifiedRecoverClosedCollar31 F ha hAll j w) = z :=
    Subtype.ext (e.trans hz.symm)
  apply Subtype.ext
  exact (congrArg (cf31A5AllAerialUnqualifiedEllipsoidProduct31 F ha hAll)
    hForget).trans (hprod.trans hU)

theorem cf31A5AllAerialUnqualifiedRecoverClosedCollar_right31
    (hTwo : m-F.grounds.card+1 = 2) (j : {j : Fin m // j ∉ F.grounds})
    (w : CF31A5AllAerialUnqualifiedInversePatch31 F ha hAll j) :
    cf31A5AllAerialUnqualifiedEllipsoidClosure31 F ha hAll
      (cf31A5AllAerialUnqualifiedRecoverClosedCollar31 F ha hAll j w) = w.val := by
  let E := CF31A5AllAerialUnqualifiedInversePatch31 F ha hAll j
  let X := cf31ARRTWOpenEllipsoidClosure31 b m
  let T := cf31A5AllAerialUnqualifiedInverseOpen31 F ha hAll j
  let A := Set.range (cf31ARRTWOpenEllipsoid31 (b:=b) (m:=m))
  let D : Set E := {w | w.val.val ∈ A}
  let l : E → X := cf31A5AllAerialUnqualifiedEllipsoidClosure31 F ha hAll ∘
    cf31A5AllAerialUnqualifiedRecoverClosedCollar31 F ha hAll j
  let r : E → X := Subtype.val
  have hl : Continuous l :=
    (cf31A5AllAerialUnqualifiedEllipsoidClosure_continuous31 F ha hAll).comp
      (cf31A5AllAerialUnqualifiedRecoverClosedCollar_continuous31 F ha hAll j)
  have hr : Continuous r := continuous_subtype_val
  have hs : D ⊆ {w : E | l w = r w} := fun u hu =>
    cf31A5AllAerialUnqualifiedRecoverClosedCollar_rightInward31 F ha hAll hTwo j u hu
  have hd : closure D = Set.univ :=
    cf31ARRTWOriginalOpenRange_denseOnOpenClosure31 T
      (cf31A5AllAerialUnqualifiedInverseOpen_isOpen31 F ha hAll j)
  apply Subtype.ext
  funext S
  apply Subtype.ext
  funext i
  let a (z : E) : ℝ × ℝ := ((l z).val S).val i
  let b (z : E) : ℝ × ℝ := ((r z).val S).val i
  have hval : Continuous (fun v : CF31ARRTWEllipsoid ↥S.val => v.val) := by
    unfold cf31ARRTWEllipsoidTopology31
    exact continuous_induced_dom
  have hproj : Continuous (fun y : X => (y.val S).val i) :=
    (continuous_apply i).comp (hval.comp ((continuous_apply S).comp continuous_subtype_val))
  have ha : Continuous a := hproj.comp hl
  have hb : Continuous b := hproj.comp hr
  have e : Set.EqOn a b D := by
    intro z hz
    exact congrArg (fun u : X => (u.val S).val i) (hs hz)
  have hD : Dense D := fun v => by rw [hd]; exact Set.mem_univ v
  exact congrFun (ha.ext_on hD hb e) w

#print axioms cf31A5AllAerialUnqualifiedInverse_memClosedCollar31
#print axioms cf31A5AllAerialUnqualifiedRecoverClosedCollar_continuous31
#print axioms cf31A5AllAerialUnqualifiedRecoverClosedCollar_rightInward31
#print axioms cf31A5AllAerialUnqualifiedRecoverClosedCollar_right31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
