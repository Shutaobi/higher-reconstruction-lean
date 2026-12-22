import HROriginalKMClosedVTranslatedBranch23Overlap
import HROriginalKMClosedFirstRatioComponentScheme

/-! The right affine half of the fifth component factors
through the genuine original V₃ chart by its p₃=1 branch.
This agrees precisely through the original V₂/V₃ pullback. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedSixthMixedLaurent
open GenericDoubleRoot Weyl Singular HROriginalChartFieldFibre HROriginalKMOriginalFieldFibrePairs
open HROriginalPublishedNamedFibre HROriginalKMClosedAdjacentVPair
open HROriginalKMClosedVSpecialization HROriginalKMPrincipalRingScheme
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

def closedFirstRatioVThreeMap :
    lineAffine K ⟶ publishedCompletedNamedFibreChart K c i hi (residue c) (some 3) :=
  exactSpecMap ((closedOrdinaryPolynomialToLine K).comp (closedVActualTranslatedThree K c i hi))

private def firstRatioVThreeOverlapRead : OriginalClosedAdjacentPairRing K c i hi 2 →+* LineAffineRing K :=
  (closedOrdinaryPolynomialToLine K).comp (closedVTranslatedOverlapRead K c i hi)

def closedFirstRatioVTwoVThreeCommon :
    lineAffine K ⟶ publishedCompletedNamedFibrePair K c i hi (residue c) (some 2) (some 3) :=
  exactSpecMap (firstRatioVThreeOverlapRead K c i hi)

theorem closedFirstRatioVTwoVThreeCommon_fst :
    closedFirstRatioVTwoVThreeCommon K c i hi ≫
      publishedCompletedNamedFibrePairFst K c i hi (residue c) (some 2) (some 3) =
      closedFirstRatioComponentRight K c i hi := by
  have h : (firstRatioVThreeOverlapRead K c i hi).comp (closedVAdjFst K c i hi 2) =
      (closedOrdinaryPolynomialToLine K).comp (closedVActualTranslatedTwo K c i hi) := by
    apply RingHom.ext
    intro x
    exact congrArg (closedOrdinaryPolynomialToLine K) (closedVTranslatedOverlapRead_fst K c i hi x)
  change exactSpecMap (firstRatioVThreeOverlapRead K c i hi) ≫
    exactSpecMap (closedVAdjFst K c i hi 2) =
    exactSpecMap ((closedOrdinaryPolynomialToLine K).comp (closedVActualTranslatedTwo K c i hi))
  simp only [exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h]

theorem closedFirstRatioVTwoVThreeCommon_snd :
    closedFirstRatioVTwoVThreeCommon K c i hi ≫
      publishedCompletedNamedFibrePairSnd K c i hi (residue c) (some 2) (some 3) =
      closedFirstRatioVThreeMap K c i hi := by
  have h : (firstRatioVThreeOverlapRead K c i hi).comp (closedVAdjSnd K c i hi 2) =
      (closedOrdinaryPolynomialToLine K).comp (closedVActualTranslatedThree K c i hi) := by
    apply RingHom.ext
    intro x
    exact congrArg (closedOrdinaryPolynomialToLine K) (closedVTranslatedOverlapRead_snd K c i hi x)
  change exactSpecMap (firstRatioVThreeOverlapRead K c i hi) ≫
    exactSpecMap (closedVAdjSnd K c i hi 2) =
    exactSpecMap ((closedOrdinaryPolynomialToLine K).comp (closedVActualTranslatedThree K c i hi))
  simp only [exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h]

theorem closedFirstRatioComponentToActualFibre_VThree :
    lineInclude K true ≫ closedFirstRatioComponentToActualFibre K c i hi =
      closedFirstRatioVThreeMap K c i hi ≫ publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some 3) := by
  rw [closedFirstRatioComponentToActualFibre_right, ← closedFirstRatioVTwoVThreeCommon_fst,
    ← closedFirstRatioVTwoVThreeCommon_snd, Category.assoc, Category.assoc,
    (publishedCompletedNamedFibrePair_isPullback K c i hi (residue c) (some 2) (some 3)).w]

#print axioms closedFirstRatioVTwoVThreeCommon_fst
#print axioms closedFirstRatioVTwoVThreeCommon_snd
#print axioms closedFirstRatioComponentToActualFibre_VThree
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedSixthMixedLaurent
