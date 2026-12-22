import HigherReconstruction.HHBarCharPolynomialModuleXRegular31
import HigherReconstruction.HHBarCharPolyQuasi

/-! X^N is regular on each homogeneous term of both of the actual
polynomial Hom complexes, by the original Axis.identify. No flatness
of the truncated scalar ring is used or asserted. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis

open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
  CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalWeights DiagonalCurved
  DiagonalRect DiagonalExterior ExteriorFiniteBasis DiagonalMixed DiagonalScalar DiagonalTower
  DiagonalOrdinary DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction CompletedMixedCoordinates
  CorrectedCycleLifts CompletedDiagonalCliffordMap CompletedDiagonalSymbol CompletedDiagonalEquiv
  EndDiagonalTwoSymbols CorrectedLiftProduct KoszulExteriorCone FormalCoordinateErasure
  FormalSeriesPartial DiagonalRegularCoefficients Polys DiagonalBar.Prism

universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I] [DecidableEq I]

theorem polySpace_XPow_regular31 [Infinite k] (S : Finset I) (n : ℤ) (N : ℕ) :
    Function.Injective (fun x : polySpace k S n =>
      (SMul.smul ((_root_.Polynomial.X : _root_.Polynomial k)^N) x : polySpace k S n)) := by
  let e : PolynomialModule k (space k S n) ≃ₗ[_root_.Polynomial k] polySpace k S n :=
    identify k S n
  intro x y h
  apply e.symm.injective
  apply polynomialModule_XPow_regular31 N
  exact (e.symm.map_smul _ x).symm.trans
    ((congrArg (fun z : polySpace k S n => e.symm z) h).trans (e.symm.map_smul _ y))

namespace Omission
variable [CharZero k] {b : I → P k I} {T : Finset I}

theorem includeP_terms_XPow_regular31 (M : Omission T b) (i j : Bool) (n : ℤ) (N : ℕ) :
    Function.Injective (fun x : (M.reducedP i j).X n =>
      (SMul.smul ((_root_.Polynomial.X : _root_.Polynomial k)^N) x : (M.reducedP i j).X n)) ∧
    Function.Injective (fun x : (M.fullP i j).X n =>
      (SMul.smul ((_root_.Polynomial.X : _root_.Polynomial k)^N) x : (M.fullP i j).X n)) := by
  letI : Infinite k := Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
  exact ⟨polySpace_XPow_regular31 (k := k) T n N, polySpace_XPow_regular31 (k := k) (∅ : Finset I) n N⟩

#print axioms polySpace_XPow_regular31
#print axioms includeP_terms_XPow_regular31
end Omission
end HigherReconstruction.Characteristic.K.Axis
