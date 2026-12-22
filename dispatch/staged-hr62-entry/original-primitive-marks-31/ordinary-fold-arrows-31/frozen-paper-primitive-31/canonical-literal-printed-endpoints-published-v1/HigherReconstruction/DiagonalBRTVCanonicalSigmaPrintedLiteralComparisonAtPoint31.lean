import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedLiteralAtModule31
import HigherReconstruction.DiagonalBRTVActualLiteralFixedEntryPV31
import HigherReconstruction.DiagonalBRTVComparisonAtPrintedPoint31

/-! Instantiate the frozen printed endpoint in the actual canonical
literal singularity, using the same fixed-chart identity dg Orlov
comparison and the already proved Coker/PV fields. No arbitrary
old comparison record is provided as an extra input. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open CategoryTheory FormalDiagonalHessian MvPowerSeries
open PointRecovery PointRecovery.Morita Axis.MatrixBar.FirstJet SYStalk.OmegaCup31
universe u v
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {D : Type v} [Fintype D] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {A : Split k I D} (e : R ≃ₐ[k] Hyp A.potential)
variable (nz : A.potential ≠ 0)
variable (hEquiv : (canonicalSigmaPrintedFunctor31 e nz).IsEquivalence)
set_option maxRecDepth 4700

def canonicalSigmaPrintedLiteralComparisonAtPoint31 :
    Singularity.ComparisonAtPrintedPoint31 A e
      (canonicalSigmaPrintedLiteralSingularity31 e nz hEquiv) nz := by
  let s := Source.presentation A e
  let a := Source.regular_fibre A nz
  refine ⟨actualLiteralCanonicalOrlov31 k s a hEquiv, ?_, ?_⟩
  · exact actualLiteralCanonicalOrlov_entry31 k s a hEquiv a (Z2.fold (point A.normalized.chart.hb))
  · exact actualLiteralCanonicalKoszul31 k s a hEquiv (parameters k I)
      (A.preserves_nonzero nz) A.normalized.chart.h _ A.normalized.chart.hb

#print axioms canonicalSigmaPrintedLiteralComparisonAtPoint31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
