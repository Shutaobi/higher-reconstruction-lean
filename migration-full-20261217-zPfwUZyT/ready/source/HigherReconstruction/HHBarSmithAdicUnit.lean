import HigherReconstruction.HHBarSmithAdicSlices
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
noncomputable section
namespace HigherReconstruction.Characteristic.K
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone
open FormalCoordinateErasure FormalSeriesPartial DiagonalRegularCoefficients
open Axis.Hyper
namespace HExt

universe u v w
variable {k : Type u} {I : Type v} {J : Type w} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I} {F : P k I} {n p q : ℤ}
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 125000
set_option linter.unusedSectionVars false
variable {R : Type*} [CommRing R]


open Axis Axis.Residual DiagonalEnriched
open HigherReconstruction.BarCoderivation (koszulSign)
open HigherReconstruction.BarTriangular (Letters Words word expand)
open HigherReconstruction.HHBarMap (unary unary_single)
open HigherReconstruction.Characteristic.Unfold (Parity Fiber Bucket)
namespace KoszulModel
variable {d : Bool} {x y : ordinary k I}
set_option maxRecDepth 3500
namespace SmithAdic
open scoped Classical
open SmithPi (reduce reduce_entry)
variable {t u v a : Plain k I} {m n p q : ℕ} {f g : P k I}
/-! The formal limit is a unit because the actual endomorphism
matrix reduces to the identity on the closed fibre. -/
theorem isUnit_at_origin (h : reduce k I t = 1) : IsUnit t := by
  let E := LinearMap.toMatrixAlgEquiv (exteriorPiBasis (P k I) I)
  let U := LinearMap.toMatrixAlgEquiv (exteriorPiBasis k I)
  let c := (MvPowerSeries.constantCoeff : P k I →+* k)
  have hm : c.mapMatrix (E t) = 1 := by
    change U.symm (c.mapMatrix (E t)) = 1 at h
    exact U.symm.injective (h.trans (map_one U.symm).symm)
  have e : IsUnit (E t).det := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff]
    change IsUnit (c (E t).det)
    rw [RingHom.map_det,hm,Matrix.det_one]
    exact isUnit_one
  have p := ((Matrix.isUnit_iff_isUnit_det (E t)).mpr e).map E.symm
  rwa [AlgEquiv.symm_apply_apply] at p

#print axioms isUnit_at_origin
end SmithAdic
end KoszulModel
end HExt
end HigherReconstruction.Characteristic.K
