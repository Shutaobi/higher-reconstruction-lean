import HigherReconstruction.DiagonalBRTVLiteralNativeNullAtScalarBoundary21
import HigherReconstruction.DiagonalBRTVStrictScalarMatchBoundary21
import HigherReconstruction.DiagonalBRTVOriginalFoldNativeCoordinateNullAt21

/-! Pass from the actual supported literal mark to the specific
original probe whose Fold is matched to it. Neither the two labels
nor their original probes are identified by fiat. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
open FormalDiagonalHessian DiagonalEnriched DiagonalDGA DiagonalRect
universe u v
variable {k : Type u} [Field k] {I : Type v} {F : P k I}

theorem originalFoldNullAt_of_matchLiteralMark21
    (V : Probe (P k I) (AddMonoidAlgebra.single 1 F)) (Q : Label F)
    (m : (literal (algebraMap k (P k I)) F).dg.Match (ULift.up (fold V)) Q)
    (h : PointRecovery.NullAt (castProbe Q)) : PointRecovery.NullAt V :=
  originalFoldNativeCoordinateMinusOne_nullAt21 V (fun i =>
    Table.Strict.minusOneBoundary_of_match21
      (literalNativeStrictScalar21 (algebraMap k (P k I)) F (MvPowerSeries.X i))
      m.rev (literalNativeCoordinateMinusOne_of_nullAt21 Q h i))

#print axioms originalFoldNullAt_of_matchLiteralMark21
end HigherReconstruction.PointRecovery.Morita.Z2
end
