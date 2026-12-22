import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialInverseClosedCollar31
import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialOriginalInwardInverse31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWOpenRangeRelativeDensity31
import Mathlib.Topology.Separation.Hausdorff

/-! The original inward right-inverse equality extends to the exact
relative open patch of the original range closure. It compares two
continuous maps into that same closure, and uses density of the
literal old ordered-open image. No deformation, chart identification,
or smoothness of a compactification is assumed. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration Topology

variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
variable (ha : 0 < F.aerials.card)
variable (y : (cfRealNearOuter31 F h).X (K:=ℝ))
variable (hAll : F.aerials = Finset.univ)

theorem cf31A5AllAerialJointRecoverClosedCollar_rightInward31
    (j : {j : Fin m // j ∉ F.grounds})
    (w : CF31A5AllAerialInversePatch31 F h ha y hAll j)
    (hw : w.val.val ∈ Set.range (cf31ARRTWOpenEllipsoid31 (b:=b) (m:=m))) :
    cf31A5AllAerialJointEllipsoidClosure31 F h ha y hAll
      (cf31A5AllAerialJointRecoverClosedCollar31 F h ha y hAll j w) = w.val := by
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
      cf31A5AllAerialMixedCommonOpen31 F h ha y hAll := by
    rw [← e]
    exact w.property.2
  obtain ⟨z,hz,_hp,hprod⟩ :=
    cf31A5AllAerialOriginalInwardInverse31 F h ha y hAll U j hgap ho
  have hForget : cf31A5AllAerialJointCommonForgetNormalBound31 F h ha y hAll
      (cf31A5AllAerialJointRecoverClosedCollar31 F h ha y hAll j w) = z :=
    Subtype.ext (e.trans hz.symm)
  apply Subtype.ext
  exact (congrArg (cf31A5AllAerialJointEllipsoidProduct31 F h ha y hAll)
    hForget).trans (hprod.trans hU)

theorem cf31A5AllAerialJointRecoverClosedCollar_right31
    (j : {j : Fin m // j ∉ F.grounds})
    (w : CF31A5AllAerialInversePatch31 F h ha y hAll j) :
    cf31A5AllAerialJointEllipsoidClosure31 F h ha y hAll
      (cf31A5AllAerialJointRecoverClosedCollar31 F h ha y hAll j w) = w.val := by
  let E := CF31A5AllAerialInversePatch31 F h ha y hAll j
  let X := cf31ARRTWOpenEllipsoidClosure31 b m
  let T := cf31A5AllAerialJointInverseOpen31 F h ha y hAll j
  let A := Set.range (cf31ARRTWOpenEllipsoid31 (b:=b) (m:=m))
  let D : Set E := {w | w.val.val ∈ A}
  let l : E → X := cf31A5AllAerialJointEllipsoidClosure31 F h ha y hAll ∘
    cf31A5AllAerialJointRecoverClosedCollar31 F h ha y hAll j
  let r : E → X := Subtype.val
  have hl : Continuous l :=
    (cf31A5AllAerialJointEllipsoidClosure_continuous31 F h ha y hAll).comp
      (cf31A5AllAerialJointRecoverClosedCollar_continuous31 F h ha y hAll j)
  have hr : Continuous r := continuous_subtype_val
  have hs : D ⊆ {w : E | l w = r w} := fun u hu =>
    cf31A5AllAerialJointRecoverClosedCollar_rightInward31 F h ha y hAll j u hu
  have hd : closure D = Set.univ :=
    cf31ARRTWOriginalOpenRange_denseOnOpenClosure31 T
      (cf31A5AllAerialJointInverseOpen_isOpen31 F h ha y hAll j)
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

#print axioms cf31A5AllAerialJointRecoverClosedCollar_rightInward31
#print axioms cf31A5AllAerialJointRecoverClosedCollar_right31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
