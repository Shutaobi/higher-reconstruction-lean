import HigherReconstruction.DiagonalPaintAtlas
import HigherReconstruction.DiagonalSignedCoordinates

noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone DiagonalRegularCoefficients
open PointRecovery PointRecovery.Morita PointRecovery.Morita.Hoch
open DiagonalBar.Paint.Signed (Graded)
universe u v

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 6200

variable {k : Type u} {I : Type v} [Field k] [CharZero k]
  [Fintype I] [DecidableEq I] {b : I → P k I} {T : Finset I}

def audit_local_graded_to_raw_keller (C : Chart T b)
    (P₀ : Panels.{u,max u v,(max u v)+1} k)
    (ordinary : Graded (P₀.small.atCat (solo (ordinaryAlgebra b))))
    (ordinaryBracket : ordinary.Gerstenhaber)
    (reduced : Graded (P₀.small.atCat (solo (algebra C.ad))))
    (reducedBracket : reduced.Gerstenhaber)
    (dense : C.DenseInvariance P₀) : C.RawKeller P₀ where
  ordinary := (Graded.coordinates (fullFrame b) ordinary ordinaryBracket).decoder (matrix_one b)
  reduced := (Graded.coordinates (frame C.ad) reduced reducedBracket).decoder C.reduced_one
  dense := dense

#print axioms audit_local_graded_to_raw_keller
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
end
