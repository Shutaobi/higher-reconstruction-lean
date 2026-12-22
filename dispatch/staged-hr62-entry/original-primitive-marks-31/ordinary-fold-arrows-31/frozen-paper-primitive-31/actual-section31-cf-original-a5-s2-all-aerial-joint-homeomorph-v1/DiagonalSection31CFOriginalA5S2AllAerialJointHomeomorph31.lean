import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialInverseForwardRead31
import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialInverseRightClosure31

/-! The original all-aerial S₂ collar is a homeomorphism onto a
relatively open part of the actual labelled ARRTW closure. Both
functions are the original native formulae, not newly chosen inverse
data. This is a local result for this two-ground outer factor.
Smooth transition maps and the global Stokes rule remain separate. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration Topology

variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
variable (ha : 0 < F.aerials.card)
variable (y : (cfRealNearOuter31 F h).X (K:=ℝ))
variable (hAll : F.aerials = Finset.univ)

def cf31A5AllAerialJointCollarToInversePatch31
    (j : {j : Fin m // j ∉ F.grounds})
    (z : cf31A5AllAerialJointCommonClosedCollar31 F h ha y hAll) :
    CF31A5AllAerialInversePatch31 F h ha y hAll j :=
  ⟨cf31A5AllAerialJointEllipsoidClosure31 F h ha y hAll z,
    (cf31A5AllAerialJointInverse_forwardRead31 F h ha y hAll j
      (cf31A5AllAerialJointCommonForgetNormalBound31 F h ha y hAll z)).1⟩

theorem cf31A5AllAerialJointCollarToInversePatch_continuous31
    (j : {j : Fin m // j ∉ F.grounds}) :
    Continuous (cf31A5AllAerialJointCollarToInversePatch31 F h ha y hAll j) := by
  apply continuous_induced_rng.mpr
  exact cf31A5AllAerialJointEllipsoidClosure_continuous31 F h ha y hAll

def cf31A5AllAerialJointCollarHomeomorph31
    (j : {j : Fin m // j ∉ F.grounds}) :
    cf31A5AllAerialJointCommonClosedCollar31 F h ha y hAll ≃ₜ
      CF31A5AllAerialInversePatch31 F h ha y hAll j where
  toFun := cf31A5AllAerialJointCollarToInversePatch31 F h ha y hAll j
  invFun := cf31A5AllAerialJointRecoverClosedCollar31 F h ha y hAll j
  left_inv z := Subtype.ext
    ((cf31A5AllAerialJointInverse_forwardRead31 F h ha y hAll j
      (cf31A5AllAerialJointCommonForgetNormalBound31 F h ha y hAll z)).2)
  right_inv w := Subtype.ext
    (cf31A5AllAerialJointRecoverClosedCollar_right31 F h ha y hAll j w)
  continuous_toFun := cf31A5AllAerialJointCollarToInversePatch_continuous31 F h ha y hAll j
  continuous_invFun := cf31A5AllAerialJointRecoverClosedCollar_continuous31 F h ha y hAll j

theorem cf31A5AllAerialJointCollar_range31
    (j : {j : Fin m // j ∉ F.grounds}) :
    Set.range (cf31A5AllAerialJointEllipsoidClosure31 F h ha y hAll) =
      {w : cf31ARRTWOpenEllipsoidClosure31 b m |
        w.val ∈ cf31A5AllAerialJointInverseOpen31 F h ha y hAll j} := by
  ext w
  constructor
  · rintro ⟨z,rfl⟩
    exact (cf31A5AllAerialJointCollarToInversePatch31 F h ha y hAll j z).property
  · intro hw
    let t : CF31A5AllAerialInversePatch31 F h ha y hAll j := ⟨w,hw⟩
    refine ⟨cf31A5AllAerialJointRecoverClosedCollar31 F h ha y hAll j t,?_⟩
    exact cf31A5AllAerialJointRecoverClosedCollar_right31 F h ha y hAll j t

theorem cf31A5AllAerialJointCollar_rangeIsOpen31
    (j : {j : Fin m // j ∉ F.grounds}) :
    IsOpen (Set.range (cf31A5AllAerialJointEllipsoidClosure31 F h ha y hAll)) := by
  rw [cf31A5AllAerialJointCollar_range31 F h ha y hAll j]
  exact (cf31A5AllAerialJointInverseOpen_isOpen31 F h ha y hAll j).preimage continuous_subtype_val

#print axioms cf31A5AllAerialJointCollarToInversePatch_continuous31
#print axioms cf31A5AllAerialJointCollarHomeomorph31
#print axioms cf31A5AllAerialJointCollar_range31
#print axioms cf31A5AllAerialJointCollar_rangeIsOpen31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
