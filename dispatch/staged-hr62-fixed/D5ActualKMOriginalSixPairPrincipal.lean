import D5ActualPrincipalPairPreimage
import D5ActualKMOriginalSixPairRanges
import D5ActualKMOriginalSixChartCartanFlat
import HROriginalKMSecondSixPairPullbacks

/-! Every ordered pair of the literal six charts has its original
denominator, read in the coordinate ring of the first chart. The
preimage is computed on the same glued scheme, not on a new model. -/
noncomputable section

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSecondSixthCartanFlat
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5ActualAffine
open W4Universal UniversalResidual HROriginalSecondPivotSpec HROriginalSecondPivotCommon
open HROriginalSecondSixthGlue HROriginalSecondSixPairPullbacks HROriginalSixPairRanges
open OriginalRatioAmbient.HROriginalSecondPivotBands OriginalRatioAmbient.HROriginalSecondVAtlasPairs
open HROriginalFirstRefinement
universe u
variable (K : Type u) [Field K] [CharZero K]

def originalActualSixPairDenominator : (i : Option (Fin 5)) → Option (Fin 5) → originalActualSixChartRing K i
  | none, none => 1
  | none, some _ => oldUBaseToPu K (oldUV K)
  | some r, none => sixthPivotDenominator K r
  | some r, some s => pivotSwitchDenominator K r (slotBand r s)

theorem originalActualSixPair_principal (i j : Option (Fin 5)) :
    (originalActualSixChartJ K i) ⁻¹ᵁ (originalActualSixChartOpen K j) =
      PrimeSpectrum.basicOpen (originalActualSixPairDenominator K i j) := by
  cases i with
  | none =>
    cases j with
    | none =>
      letI := literalSixChartIncl_open K none
      change (literalSixChartIncl K none) ⁻¹ᵁ (literalSixChartIncl K none).opensRange =
        PrimeSpectrum.basicOpen (1 : OldUPrincipal K)
      rw [← Scheme.Hom.image_top_eq_opensRange, Scheme.Hom.preimage_image_eq, PrimeSpectrum.basicOpen_one]
    | some s =>
      letI := literalSixChartIncl_open K (some s)
      letI := oldVDenseUToPu_open K
      exact nativeActualPrincipalPairPreimage (literalSixChartIncl K none) (literalSixChartIncl K (some s))
        (literalSix_vSixth_pullback K s).flip (oldUBaseToPu K (oldUV K)) (originalMixedToSixth_fst_range K)
  | some r =>
    cases j with
    | none =>
      letI := literalSixChartIncl_open K none
      letI := originalMixedToV_open K r
      exact nativeActualPrincipalPairPreimage (literalSixChartIncl K (some r)) (literalSixChartIncl K none)
        (literalSix_vSixth_pullback K r) (sixthPivotDenominator K r) (originalMixedToV_fst_range K r)
    | some s =>
      letI := literalSixChartIncl_open K (some s)
      letI := vAtlasF_open K r s
      exact nativeActualPrincipalPairPreimage (literalSixChartIncl K (some r)) (literalSixChartIncl K (some s))
        (literalSix_vv_pullback K r s) (pivotSwitchDenominator K r (slotBand r s)) (originalVPair_fst_range K r s)

#print axioms originalActualSixPair_principal
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSecondSixthCartanFlat
end
