import HROriginalKMClosedFirstRatioComponentMixedRead
import HROriginalKMClosedFieldOrdinaryLineCompare
import HROriginalKMPublishedCompletedNamedFibrePair

/-! The fifth marked P¹ maps into the genuine published completed
closed fibre using the sixth affine chart and the original q₂=1
branch. Both agree through the actual native mixed pullback. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedSixthMixedLaurent
open GenericDoubleRoot Weyl Singular
open HROriginalChartFieldFibre HROriginalKMPrincipalRingScheme HROriginalPublishedNamedFibre
open HROriginalKMClosedVSpecialization HROriginalKMOriginalFieldFibrePairs
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
open AlgebraicGeometry.Scheme.HROriginalKMTwoChartGlue
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

private def firstRatioToLineLeftRead : ClosedSixthField K c i hi →+* LineAffineRing K :=
  (closedOrdinaryPolynomialToLine K).comp (closedSixthFieldPolynomialEquiv K c i hi).toRingHom

private def firstRatioToLineRightRead : ClosedVField K c i hi 2 →+* LineAffineRing K :=
  (closedOrdinaryPolynomialToLine K).comp (closedVActualTranslatedTwo K c i hi)

private def firstRatioToLineCommonRead : ClosedSixthMixedField K c i hi 2 →+* LineCommonRing K :=
  (closedOrdinaryLaurentToLine K).comp (closedSixthMixedFieldEquiv K c i hi 2).toRingHom

def closedFirstRatioComponentLeft :
    lineAffine K ⟶ publishedCompletedNamedFibreChart K c i hi (residue c) none :=
  exactSpecMap (firstRatioToLineLeftRead K c i hi)

def closedFirstRatioComponentRight :
    lineAffine K ⟶ publishedCompletedNamedFibreChart K c i hi (residue c) (some 2) :=
  exactSpecMap (firstRatioToLineRightRead K c i hi)

def closedFirstRatioComponentCommon :
    lineCommon K ⟶ publishedCompletedNamedFibrePair K c i hi (residue c) none (some 2) :=
  exactSpecMap (firstRatioToLineCommonRead K c i hi)

theorem closedFirstRatioComponentCommon_fst :
    closedFirstRatioComponentCommon K c i hi ≫ publishedCompletedNamedFibrePairFst K c i hi (residue c) none (some 2) =
      lineLeft K ≫ closedFirstRatioComponentLeft K c i hi := by
  have h : (firstRatioToLineCommonRead K c i hi).comp
      (originalSixFieldPairFst K c i hi (residue c) none (some 2)) =
      (lineCommonRead K).comp (firstRatioToLineLeftRead K c i hi) := by
    apply RingHom.ext
    intro a
    change closedOrdinaryLaurentToLine K (closedSixthMixedFieldEquiv K c i hi 2
      (originalSixFieldPairFst K c i hi (residue c) none (some 2) a)) =
      lineCommonRead K (closedOrdinaryPolynomialToLine K (closedSixthFieldPolynomialEquiv K c i hi a))
    rw [closedSixthMixedFieldEquiv_fst]
    exact DFunLike.congr_fun (closedOrdinaryLaurentToLine_pos K) _
  change exactSpecMap (firstRatioToLineCommonRead K c i hi) ≫
    exactSpecMap (originalSixFieldPairFst K c i hi (residue c) none (some 2)) =
    exactSpecMap (lineCommonRead K) ≫ exactSpecMap (firstRatioToLineLeftRead K c i hi)
  simp only [exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h]

theorem closedFirstRatioComponentCommon_snd :
    closedFirstRatioComponentCommon K c i hi ≫ publishedCompletedNamedFibrePairSnd K c i hi (residue c) none (some 2) =
      lineRight K ≫ closedFirstRatioComponentRight K c i hi := by
  have h : (firstRatioToLineCommonRead K c i hi).comp
      (originalSixFieldPairSnd K c i hi (residue c) none (some 2)) =
      (lineOtherRead K).comp (firstRatioToLineRightRead K c i hi) := by
    apply RingHom.ext
    intro a
    change closedOrdinaryLaurentToLine K (closedSixthMixedFieldEquiv K c i hi 2
      (originalSixFieldPairSnd K c i hi (residue c) none (some 2) a)) =
      lineOtherRead K (closedOrdinaryPolynomialToLine K (closedVActualTranslatedTwo K c i hi a))
    rw [closedFirstRatioMixedRead_snd]
    exact DFunLike.congr_fun (closedOrdinaryLaurentToLine_neg K) _
  change exactSpecMap (firstRatioToLineCommonRead K c i hi) ≫
    exactSpecMap (originalSixFieldPairSnd K c i hi (residue c) none (some 2)) =
    exactSpecMap (lineOtherRead K) ≫ exactSpecMap (firstRatioToLineRightRead K c i hi)
  simp only [exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h]

private theorem closedFirstRatioComponent_agrees :
    lineLeft K ≫ (closedFirstRatioComponentLeft K c i hi ≫
        publishedCompletedNamedFibreChartIncl K c i hi (residue c) none) =
      lineRight K ≫ (closedFirstRatioComponentRight K c i hi ≫
        publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some 2)) := by
  rw [← Category.assoc, ← Category.assoc, ← closedFirstRatioComponentCommon_fst,
    ← closedFirstRatioComponentCommon_snd, Category.assoc, Category.assoc,
    (publishedCompletedNamedFibrePair_isPullback K c i hi (residue c) none (some 2)).w]

def closedFirstRatioComponentToActualFibre : markedP1 K ⟶ publishedCompletedFieldFibre K c i hi (residue c) :=
  descend (lineLeft K) (lineRight K)
    (closedFirstRatioComponentLeft K c i hi ≫ publishedCompletedNamedFibreChartIncl K c i hi (residue c) none)
    (closedFirstRatioComponentRight K c i hi ≫ publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some 2))
    (closedFirstRatioComponent_agrees K c i hi)

theorem closedFirstRatioComponentToActualFibre_left :
    lineInclude K false ≫ closedFirstRatioComponentToActualFibre K c i hi =
      closedFirstRatioComponentLeft K c i hi ≫ publishedCompletedNamedFibreChartIncl K c i hi (residue c) none :=
  descend_left _ _ _ _ _

theorem closedFirstRatioComponentToActualFibre_right :
    lineInclude K true ≫ closedFirstRatioComponentToActualFibre K c i hi =
      closedFirstRatioComponentRight K c i hi ≫ publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some 2) :=
  descend_right _ _ _ _ _

#print axioms closedFirstRatioComponentCommon_fst
#print axioms closedFirstRatioComponentCommon_snd
#print axioms closedFirstRatioComponentToActualFibre_left
#print axioms closedFirstRatioComponentToActualFibre_right
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedSixthMixedLaurent
