import HROriginalKMOriginalRawAmbientResidualPullback

/-! The next genuine principal restriction is the reciprocal first
coordinate of the raw projective ambient, not a new ring kernel.
The pasted square compares the actual mixed graph cut with its
actual whole original graph and the original full affine ambient. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalRawAmbientMixedPullback
open W4Universal RawProjectiveMixedSwitch HROriginalKMRawGraphPrincipalOpens HROriginalKMPrincipalRingScheme
open HROriginalKMNativePrincipalCartesianness HROriginalKMOriginalRawAmbientResidualPullback
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance exactMixedUnderlyingWholeAmbient : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance exactMixedUnderlyingResidualAmbient (J : Finset (Fin 4)) : CommRing (WholeRawResidualAmbient K J) :=
  inferInstanceAs (CommRing (Localization.Away (denominator (FirstUProduct K) J)))
local instance exactMixedNativeFirstReciprocalRing : CommRing (FirstRawProjectiveReciprocal K) :=
  inferInstanceAs (CommRing (Localization.Away (firstFullWireRatio K)))
local instance exactMixedNativeAmbient (J : Finset (Fin 4)) : CommRing (ActualRawMixedFrameAmbient K J) :=
  inferInstanceAs (CommRing (Local (FirstRawProjectiveReciprocal K) J))
local instance exactMixedNativeDense : CommRing (OldVDenseU K) :=
  inferInstanceAs (CommRing (Localization.Away (gCoeff K (MvPolynomial.X none))))
local instance exactMixedNativeResidualCut (s : Bool) (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    CommRing (WholeRawSameSideCut K s f J) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideDense K s f J))
local instance exactMixedNativeMixedCut (s : Bool) (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    CommRing (ActualRawProjectiveFrameCut K ⟨s, f⟩ J) :=
  Ideal.Quotient.commRing (RingHom.ker (actualRawProjectiveFrameDense K ⟨s, f⟩ J))

def originalRawMixedAmbientSpec (J : Finset (Fin 4)) : Scheme.{u} :=
  Spec (CommRingCat.of (ActualRawMixedFrameAmbient K J))

def originalRawMixedAmbientToResidual (J : Finset (Fin 4)) :
    originalRawMixedAmbientSpec K J ⟶ originalRawResidualAmbientSpec K J :=
  exactSpecMap (actualRawResidualToFirstRatio K J)

def originalRawMixedGraphToAmbient (s : Bool) (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    Spec (CommRingCat.of (ActualRawProjectiveFrameCut K ⟨s, f⟩ J)) ⟶ originalRawMixedAmbientSpec K J :=
  exactSpecMap (ActualGraphCut.cutRead (actualRawProjectiveFrameDense K ⟨s, f⟩ J))

theorem originalRawMixedGraph_ambient_pullback (s : Bool) (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    IsPullback (exactSpecMap (wholeRawSameSideCutFirstRatioRestriction K s f J))
      (originalRawMixedGraphToAmbient K s f J)
      (originalRawResidualGraphToAmbient K s f J) (originalRawMixedAmbientToResidual K J) := by
  let φ := ActualGraphCut.cutRead (wholeRawSameSideDense K s f J)
  let ρ := actualRawResidualToFirstRatio K J
  let σ := wholeRawSameSideCutFirstRatioRestriction K s f J
  let ψ := ActualGraphCut.cutRead (actualRawProjectiveFrameDense K ⟨s, f⟩ J)
  have h : σ.comp φ = ψ.comp ρ := RingHom.ext (wholeRawSameSideCutFirstRatioRestriction_mk K s f J)
  exact nativeSpec_principal_pair_pullback
    (wholeRawResidualFirstRatioDen K J) φ ρ σ ψ (wholeRawResidualFirstRatioOpenEquiv K J)
    (wholeRawSameSideCutFirstRatioEquiv K s f J) (wholeRawResidualFirstRatioOpenEquiv_comp K J).symm rfl h

theorem originalRawMixedGraph_whole_ambient_pullback (s : Bool) (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    IsPullback (exactSpecMap (rawWholeToMixedRing K s f J)) (originalRawMixedGraphToAmbient K s f J)
      (originalRawFrameClosureInclusion K s f) (originalRawMixedAmbientToResidual K J ≫ originalRawResidualAmbientIncl K J) := by
  have h := (originalRawMixedGraph_ambient_pullback K s f J).paste_horiz (originalRawResidualGraph_ambient_pullback K s f J)
  simpa only [rawWholeToMixedRing, exactSpecMap, CommRingCat.ofHom_comp, Spec.map_comp] using h

#print axioms originalRawMixedGraph_ambient_pullback
#print axioms originalRawMixedGraph_whole_ambient_pullback
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalRawAmbientMixedPullback
