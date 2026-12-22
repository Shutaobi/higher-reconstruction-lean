import HROriginalKMSecondVAtlasRawTriple

/-! A rotation of genuinely original triple rings reads two native
old pivot chart values whenever their already fixed dense reads
agree. No Wire quotient and no composition of ring homs is unfolded. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
open CategoryTheory CategoryTheory.Limits
open W4Universal UniversalResidual HROriginalSecondChartOriginalSurface
open OriginalRatioAmbient OriginalRatioAmbient.HROriginalSecondPivotBands OriginalRatioAmbient.HROriginalSecondVAtlasRawTriple
universe u
variable (K : Type u) [Field K] [CharZero K] (r s t : Fin 5)

theorem originalVVVRotate_chart_values (a : EAt K s) (b : EAt K r)
    (h : residualDenseSigma K s a = residualDenseSigma K r b) :
    rawCycleRing K r s t (openSwitchedPivot K s (tripleBand s t r) a) =
      openSwitchedPivot K r (tripleBand r s t) b := by
  apply localizedResidualSigma_injective K r (tripleBand r s t)
  calc
    _ = localizedResidualSigma K s (tripleBand s t r) (openSwitchedPivot K s (tripleBand s t r) a) :=
      rawCycleRing_dense K r s t _
    _ = residualDenseSigma K s a := localizedResidualSigma_read K s (tripleBand s t r) a
    _ = residualDenseSigma K r b := h
    _ = _ := (localizedResidualSigma_read K r (tripleBand r s t) b).symm

#print axioms originalVVVRotate_chart_values
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
