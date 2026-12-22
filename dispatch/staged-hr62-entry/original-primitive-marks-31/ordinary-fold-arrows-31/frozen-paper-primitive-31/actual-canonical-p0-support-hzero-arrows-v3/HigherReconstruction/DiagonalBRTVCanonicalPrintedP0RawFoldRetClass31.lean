import HigherReconstruction.DiagonalBRTVCanonicalPrintedP0RawCycles31
import HigherReconstruction.DiagonalBRTVOrdinaryRawEntryHZeroMapAt31

/-! The actual printed retraction under the fixed raw H⁰ map,
with both original endpoints supplied before applying the map. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open CategoryTheory FormalDiagonalHessian MvPowerSeries
open PointRecovery PointRecovery.Morita Characteristic.Upper Axis.MatrixBar.FirstJet
universe u v
variable {k I : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {D : Type v} [Fintype D] (A : Split k I D)

theorem canonicalPrintedP0RawFoldRetClass31 :
    ordinaryRawEntryHZeroMapAt31 A.normalized.potential (Source.splitClosed A)
      (X:=(point A.normalized.chart.hb)) (Y:=(frozenPrintedPrimitiveMF31 A))
      (Table.degreeZero (canonicalPrintedP0RawRetCycle31 A)) =
    canonicalSigmaPrintedRetClass31 A :=
  ordinaryRawEntryHZeroMapAt_cycle31 A.normalized.potential (Source.splitClosed A)
    (canonicalPrintedP0RawRetCycle31 A)

#print axioms canonicalPrintedP0RawFoldRetClass31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
