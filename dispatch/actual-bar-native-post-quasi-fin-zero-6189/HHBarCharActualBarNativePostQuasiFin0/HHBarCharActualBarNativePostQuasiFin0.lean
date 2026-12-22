import HigherReconstruction.HHBarCharActualGeometricPostLinearQuasiFin0

/-! The original finite-support bar detects arbitrary objectwise
quasi-isomorphisms on its own coefficient source, not only p_geo. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar

open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open DiagonalEnriched DiagonalOrdinary.Biaction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone
open DiagonalRegularCoefficients FormalCoordinateErasure FormalSeriesPartial
open BarTriangular BarCoderivation BarDesuspension HHBarMap

variable {k : Type} {n : ℕ} [Field k] [CharZero k]
  {b : Fin n → P k (Fin n)} {T : Finset (Fin n)} (ad : Adapted T b)
  {U V : ModuleR (enveloped (incl ad) (incl_inj ad)).source}

theorem actualAlgebraicGeometricBar_postLinear_quasi_fin0
    (f : Natural U V) (hf : f.QuasiIso) :
    Quasi (postLinear (actualAlgebraicGeometricBar ad) f) :=
  actualPostLinear_quasi_of_covariantConeAcyclic (P := actualAlgebraicGeometricBar ad) f
    (DiagonalBar.actualWholeBarCochains_acyclic_of_acyclicTarget (k := k) (I := Fin n) (b := b)
      (frame ad) (incl ad) (incl_inj ad) (coneOf f) (acyclic_cone (f.atObj ()) (hf ())))

#print axioms actualAlgebraicGeometricBar_postLinear_quasi_fin0
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
