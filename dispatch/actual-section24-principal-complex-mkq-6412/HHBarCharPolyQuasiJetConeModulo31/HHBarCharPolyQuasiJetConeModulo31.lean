import HigherReconstruction.HHBarCharPrismMappingConeExact31
import HigherReconstruction.HHBarCharPrismRegularScalarExact31
import HigherReconstruction.HHBarCharPolyQuasiTermXRegular31

/-! The same original reducedP-to-fullP cone is exact modulo X^N in
every integer degree, with a native primitive and an explicit discarded
multiple of X^N. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.Omission

open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
  CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalWeights DiagonalCurved
  DiagonalRect DiagonalExterior ExteriorFiniteBasis DiagonalMixed DiagonalScalar DiagonalTower
  DiagonalOrdinary DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction CompletedMixedCoordinates
  CorrectedCycleLifts CompletedDiagonalCliffordMap CompletedDiagonalSymbol CompletedDiagonalEquiv
  EndDiagonalTwoSymbols CorrectedLiftProduct KoszulExteriorCone FormalCoordinateErasure
  FormalSeriesPartial DiagonalRegularCoefficients Polys DiagonalTriangle

universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T : Finset I}

abbrev originalPolyIncludeCone31 (M : Omission T b) (i j : Bool) :=
  mappingCone (M.includeP i j)

theorem includeP_cone_XPow_regular31 (M : Omission T b) (i j : Bool) (N : ℕ) (n : ℤ) :
    Function.Injective (fun x : (M.originalPolyIncludeCone31 i j).X n =>
      (_root_.Polynomial.X : _root_.Polynomial k)^N • x) :=
  mappingCone_scalar_regular31 (M.includeP i j) (_root_.Polynomial.X ^ N)
    (fun m => (M.includeP_terms_XPow_regular31 i j m N).1)
    (fun m => (M.includeP_terms_XPow_regular31 i j m N).2) n

theorem includeP_cone_exact_mod_XPow31 (M : Omission T b) (i j : Bool) (N : ℕ)
    (n : ℤ) (x : (M.originalPolyIncludeCone31 i j).X (n + 1))
    (y : (M.originalPolyIncludeCone31 i j).X (n + 1 + 1))
    (h : (M.originalPolyIncludeCone31 i j).d (n + 1) x =
      (_root_.Polynomial.X : _root_.Polynomial k)^N • y) :
    ∃ (a : (M.originalPolyIncludeCone31 i j).X n)
      (w : (M.originalPolyIncludeCone31 i j).X (n + 1)),
      (M.originalPolyIncludeCone31 i j).d n a =
        x - (_root_.Polynomial.X : _root_.Polynomial k)^N • w :=
  principalScalar_exact_modulo31 (M.originalPolyIncludeCone31 i j) (_root_.Polynomial.X ^ N)
    (M.includeP_cone_XPow_regular31 i j N)
    (mappingCone_everyCycleBoundary31 (M.includeP i j) (M.quasiP i j)) n x y h

#print axioms includeP_cone_XPow_regular31
#print axioms includeP_cone_exact_mod_XPow31
end HigherReconstruction.Characteristic.K.Axis.Omission
