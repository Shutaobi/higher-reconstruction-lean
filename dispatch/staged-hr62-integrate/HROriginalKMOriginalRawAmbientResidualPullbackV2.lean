import HROriginalKMNativePrincipalCartesianness
import HROriginalKMRawGraphPrincipalOpens
import D5GeoKMUniversalOriginalRawFrameAffineClosureUniversal

/-! In each whole raw before-wire ambient frame, the actual
unlocalized closure restricts to its exact residual-slot kernel.
The square lands in the original polynomial affine ambient and
inverts precisely its own residual denominator (not the first one). -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalRawAmbientResidualPullback
open W4Universal RawProjectiveMixedSwitch HROriginalKMRawGraphPrincipalOpens HROriginalKMPrincipalRingScheme
open HROriginalKMNativePrincipalCartesianness
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance exactRawWholeAmbientRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance exactRawResidualAmbientRing (J : Finset (Fin 4)) : CommRing (WholeRawResidualAmbient K J) :=
  inferInstanceAs (CommRing (Localization.Away (denominator (FirstUProduct K) J)))
local instance exactRawDenseRing : CommRing (OldVDenseU K) :=
  inferInstanceAs (CommRing (Localization.Away (gCoeff K (MvPolynomial.X none))))
local instance exactRawWholeCutRing (s : Bool) (f : Fin 4 → Bool) :
    CommRing (OriginalRawFrameClosureRing K s f) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K s f))
local instance exactRawResidualCutRing (s : Bool) (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    CommRing (WholeRawSameSideCut K s f J) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideDense K s f J))

def originalRawResidualAmbientSpec (J : Finset (Fin 4)) : Scheme.{u} :=
  Spec (CommRingCat.of (WholeRawResidualAmbient K J))

def originalRawResidualAmbientIncl (J : Finset (Fin 4)) :
    originalRawResidualAmbientSpec K J ⟶ Spec (CommRingCat.of (FirstOriginalReciprocalRawFour K)) :=
  exactSpecMap (openRead (FirstUProduct K) J)

def originalRawResidualGraphToAmbient (s : Bool) (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    Spec (CommRingCat.of (WholeRawSameSideCut K s f J)) ⟶ originalRawResidualAmbientSpec K J :=
  exactSpecMap (ActualGraphCut.cutRead (wholeRawSameSideDense K s f J))

theorem originalRawResidualGraph_ambient_pullback (s : Bool) (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    IsPullback (exactSpecMap (rawSameSideFstRing K s f J)) (originalRawResidualGraphToAmbient K s f J)
      (originalRawFrameClosureInclusion K s f) (originalRawResidualAmbientIncl K J) := by
  let φ := ActualGraphCut.cutRead (wholeRawSameSideBaseDense K s f)
  let ρ := openRead (FirstUProduct K) J
  let σ := rawSameSideFstRing K s f J
  let ψ := ActualGraphCut.cutRead (wholeRawSameSideDense K s f J)
  have h : σ.comp φ = ψ.comp ρ := RingHom.ext (rawSameSideFstRing_mk K s f J)
  exact nativeSpec_principal_pair_pullback
    (denominator (FirstUProduct K) J) φ ρ σ ψ (RingEquiv.refl _)
    (wholeRawSameSideCutPrincipalEquiv K s f J).symm rfl rfl h

#print axioms originalRawResidualGraph_ambient_pullback
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalRawAmbientResidualPullback
