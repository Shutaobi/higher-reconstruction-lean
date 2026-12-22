import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialUnqualifiedForwardRead31
import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialUnqualifiedRightClosure31

/-! The original 3051 all-aerial S₂ collar, without any restriction on
its escaping edges, is a homeomorphism onto an actual relatively open
part of the original ordered ARRTW product closure. The inverse uses
the same full- and B-factor reads at every point, including zero
radius. This concerns the one-cluster/two-ground exterior only. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration Topology

variable {b m : ℕ} {G : Codim b m} (F : RealFace G)
variable (ha : 0 < F.aerials.card) (hAll : F.aerials = Finset.univ)

def cf31A5AllAerialUnqualifiedCollarToInversePatch31
    (hTwo : m-F.grounds.card+1 = 2) (j : {j : Fin m // j ∉ F.grounds})
    (z : cf31A5AllAerialUnqualifiedCommonClosedCollar31 F ha hAll) :
    CF31A5AllAerialUnqualifiedInversePatch31 F ha hAll j :=
  ⟨cf31A5AllAerialUnqualifiedEllipsoidClosure31 F ha hAll z,
    (cf31A5AllAerialUnqualifiedInverse_forwardRead31 F ha hAll hTwo j
      (cf31A5AllAerialUnqualifiedCommonForgetNormalBound31 F ha hAll z)).1⟩

theorem cf31A5AllAerialUnqualifiedCollarToInversePatch_continuous31
    (hTwo : m-F.grounds.card+1 = 2) (j : {j : Fin m // j ∉ F.grounds}) :
    Continuous (cf31A5AllAerialUnqualifiedCollarToInversePatch31 F ha hAll hTwo j) := by
  apply continuous_induced_rng.mpr
  exact cf31A5AllAerialUnqualifiedEllipsoidClosure_continuous31 F ha hAll

def cf31A5AllAerialUnqualifiedCollarHomeomorph31
    (hTwo : m-F.grounds.card+1 = 2) (j : {j : Fin m // j ∉ F.grounds}) :
    cf31A5AllAerialUnqualifiedCommonClosedCollar31 F ha hAll ≃ₜ
      CF31A5AllAerialUnqualifiedInversePatch31 F ha hAll j where
  toFun := cf31A5AllAerialUnqualifiedCollarToInversePatch31 F ha hAll hTwo j
  invFun := cf31A5AllAerialUnqualifiedRecoverClosedCollar31 F ha hAll j
  left_inv z := Subtype.ext
    ((cf31A5AllAerialUnqualifiedInverse_forwardRead31 F ha hAll hTwo j
      (cf31A5AllAerialUnqualifiedCommonForgetNormalBound31 F ha hAll z)).2)
  right_inv w := Subtype.ext
    (cf31A5AllAerialUnqualifiedRecoverClosedCollar_right31 F ha hAll hTwo j w)
  continuous_toFun := cf31A5AllAerialUnqualifiedCollarToInversePatch_continuous31 F ha hAll hTwo j
  continuous_invFun := cf31A5AllAerialUnqualifiedRecoverClosedCollar_continuous31 F ha hAll j

theorem cf31A5AllAerialUnqualifiedCollar_range31
    (hTwo : m-F.grounds.card+1 = 2) (j : {j : Fin m // j ∉ F.grounds}) :
    Set.range (cf31A5AllAerialUnqualifiedEllipsoidClosure31 F ha hAll) =
      {w : cf31ARRTWOpenEllipsoidClosure31 b m |
        w.val ∈ cf31A5AllAerialUnqualifiedInverseOpen31 F ha hAll j} := by
  ext w
  constructor
  · rintro ⟨z,rfl⟩
    exact (cf31A5AllAerialUnqualifiedCollarToInversePatch31 F ha hAll hTwo j z).property
  · intro hw
    let t : CF31A5AllAerialUnqualifiedInversePatch31 F ha hAll j := ⟨w,hw⟩
    refine ⟨cf31A5AllAerialUnqualifiedRecoverClosedCollar31 F ha hAll j t,?_⟩
    exact cf31A5AllAerialUnqualifiedRecoverClosedCollar_right31 F ha hAll hTwo j t

theorem cf31A5AllAerialUnqualifiedCollar_rangeIsOpen31
    (hTwo : m-F.grounds.card+1 = 2) (j : {j : Fin m // j ∉ F.grounds}) :
    IsOpen (Set.range (cf31A5AllAerialUnqualifiedEllipsoidClosure31 F ha hAll)) := by
  rw [cf31A5AllAerialUnqualifiedCollar_range31 F ha hAll hTwo j]
  exact (cf31A5AllAerialUnqualifiedInverseOpen_isOpen31 F ha hAll j).preimage continuous_subtype_val

#print axioms cf31A5AllAerialUnqualifiedCollarToInversePatch_continuous31
#print axioms cf31A5AllAerialUnqualifiedCollarHomeomorph31
#print axioms cf31A5AllAerialUnqualifiedCollar_range31
#print axioms cf31A5AllAerialUnqualifiedCollar_rangeIsOpen31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
