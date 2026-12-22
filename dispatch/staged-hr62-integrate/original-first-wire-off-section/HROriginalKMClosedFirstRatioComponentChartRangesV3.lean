import HROriginalKMClosedVTranslatedTwoDenTable
import HROriginalKMClosedVActualBranchDenReads
import HROriginalKMClosedFirstRatioComponentScheme
import HROriginalKMClosedFibreChartInverseRange

/-! Exact local restrictions of the fifth actual component to
all six original chart opens. The V₂-side and sixth-side test
schemes are the two halves of the same marked P¹. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedSixthMixedLaurent
open GenericDoubleRoot Weyl Singular HROriginalChartFieldFibre
open HROriginalKMOriginalFieldFibrePairs HROriginalSecondChartOriginalSurface
open HROriginalPublishedNamedFibre HROriginalKMPrincipalRingScheme
open HROriginalKMClosedVSpecialization HROriginalKMSixChartActualPrincipalRings
open W4Universal UniversalResidual OriginalRatioAmbient OriginalRatioAmbient.HROriginalSecondPivotBands
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem closedFirstRatioComponentLeft_preimage (b : Option (Fin 5)) :
    (closedFirstRatioComponentLeft K c i hi ≫
      publishedCompletedNamedFibreChartIncl K c i hi (residue c) none).base ⁻¹'
      Set.range (publishedCompletedNamedFibreChartIncl K c i hi (residue c) b).base =
    (↑(PrimeSpectrum.basicOpen (if b=none then 1 else lineX K)) : Set (PrimeSpectrum (LineAffineRing K))) := by
  let f := (closedOrdinaryPolynomialToLine K).comp (closedSixthFieldPolynomialEquiv K c i hi).toRingHom
  have h := publishedCompletedClosedChart_test_preimage K c i hi none b f
  change (exactSpecMap f ≫ publishedCompletedNamedFibreChartIncl K c i hi (residue c) none).base ⁻¹'
    Set.range (publishedCompletedNamedFibreChartIncl K c i hi (residue c) b).base = _
  rw [h]
  cases b with
  | none =>
    have h1 : originalSixFieldPairFstDen K c i hi (residue c) none none = 1 := by
      change originalChartFieldFibre_oldWireRead c (originalSixthSurfaceScalar K) i hi (residue c) 1 = 1
      rw [map_one]
    rw [h1, map_one, if_pos rfl]
  | some r =>
    have hX : f (originalSixFieldPairFstDen K c i hi (residue c) none (some r)) = lineX K :=
      (congrArg (closedOrdinaryPolynomialToLine K) (closedSixthMixedFieldDen_read K c i hi r)).trans
        (closedOrdinaryPolynomialToLine_X K)
    have hn : (some r : Option (Fin 5)) ≠ none := by simp
    rw [hX, if_neg hn]

theorem closedFirstRatioComponentRight_preimage (b : Option (Fin 5)) :
    (closedFirstRatioComponentRight K c i hi ≫
      publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some 2)).base ⁻¹'
      Set.range (publishedCompletedNamedFibreChartIncl K c i hi (residue c) b).base =
    (↑(PrimeSpectrum.basicOpen ((lineX K) ^ (match b with
      | none => 6
      | some s => closedVTranslatedTwoExp s))) : Set (PrimeSpectrum (LineAffineRing K))) := by
  let f := (closedOrdinaryPolynomialToLine K).comp (closedVActualTranslatedTwo K c i hi)
  have h := publishedCompletedClosedChart_test_preimage K c i hi (some 2) b f
  change (exactSpecMap f ≫ publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some 2)).base ⁻¹'
    Set.range (publishedCompletedNamedFibreChartIncl K c i hi (residue c) b).base = _
  rw [h, closedVActualAnyDen_read]
  change (↑(PrimeSpectrum.basicOpen (closedOrdinaryPolynomialToLine K
    (closedVActualTranslatedTwo K c i hi (closedVActualPolynomialRead K c i hi 2
      (closedVPivotSpecialize K 2 (originalSixPairFstDen K (some 2) b)))))) :
    Set (PrimeSpectrum (LineAffineRing K))) = _
  have hv := closedVActualBranchRead_poly K c i hi 2
    (closedVAxisRead K true 1) (closedVTranslatedTwo_kills K)
    (closedVPivotSpecialize K 2 (originalSixPairFstDen K (some 2) b))
  change closedVActualTranslatedTwo K c i hi (closedVActualPolynomialRead K c i hi 2
    (closedVPivotSpecialize K 2 (originalSixPairFstDen K (some 2) b))) = _ at hv
  rw [hv]
  cases b with
  | none =>
    change (↑(PrimeSpectrum.basicOpen (closedOrdinaryPolynomialToLine K
      (closedVAxisRead K true 1 (closedVPivotSpecialize K 2 (sixthPivotDenominator K 2))))) :
      Set (PrimeSpectrum (LineAffineRing K))) = _
    rw [closedVTranslatedTwo_sixthDen, map_pow, closedOrdinaryPolynomialToLine_X]
  | some s =>
    change (↑(PrimeSpectrum.basicOpen (closedOrdinaryPolynomialToLine K
      (closedVAxisRead K true 1 (closedVPivotSpecialize K 2 (pivotSwitchDenominator K 2 (slotBand 2 s)))))) :
      Set (PrimeSpectrum (LineAffineRing K))) = _
    rw [closedVTranslatedTwo_VDen_table, map_pow, closedOrdinaryPolynomialToLine_X]

#print axioms closedFirstRatioComponentLeft_preimage
#print axioms closedFirstRatioComponentRight_preimage
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedSixthMixedLaurent
