import HigherReconstruction.HHBarFoldLower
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
/-! Reinsert the unique possible Laurent power at an entry of a
prescribed degree, taking zero if the two row parities are incompatible. -/
open scoped Classical

def restoreEntry (n : ℤ) (a : P k I) : Target k I :=
  if 2*(n/2)=n then AddMonoidAlgebra.single (n/2) a else 0

theorem entry_grade (n : ℤ) (a : P k I) : Mono n (restoreEntry n a) := by
  unfold restoreEntry
  split
  · exact Mono.single _ _ ‹_›
  · exact Mono.zero n

theorem entry_lower (n : ℤ) (a : P k I) :
    atOne k I (restoreEntry n a) = if 2*(n/2)=n then a else 0 := by
  unfold restoreEntry
  split <;> simp

theorem entry_invert {a : Target k I} (ha : Mono n a) :
    restoreEntry n (atOne k I a) = a := by
  unfold restoreEntry
  split
  · rw [ha.pack,atOne_single]
  · exact (ha.odd_zero ‹_›).symm

theorem entry_other {a : Target k I} (ha : Mono n a) (hne : p%2 ≠ n%2) :
    restoreEntry p (atOne k I a) = 0 := by
  by_cases h : 2*(p/2) = p
  · rw [ha.odd_zero (by omega),map_zero,restoreEntry,if_pos h,AddMonoidAlgebra.single_zero]
  · rw [restoreEntry,if_neg h]

theorem entry_sum (n : ℤ) (a c : P k I) :
    restoreEntry n (a+c) = restoreEntry n a + restoreEntry n c := by
  unfold restoreEntry
  split
  · rw [AddMonoidAlgebra.single_add]
  · exact (zero_add _).symm

def matrixAt (n : ℤ) (z : Plain k I) : Matrix (Leg I) (Leg I) (Target k I) :=
  fun i j => restoreEntry (n+len I i-len I j) (coeffs z i j)

def restore (n : ℤ) (z : Plain k I) : ordinary k I :=
  (LinearMap.toMatrixAlgEquiv (exteriorPiBasis (Target k I) I)).symm (matrixAt n z)

theorem restore_coeffs (n : ℤ) (z : Plain k I) (i j : Leg I) :
    coeffs (restore n z) i j = restoreEntry (n+len I i-len I j) (coeffs z i j) := by
  rw [coeffs,← LinearMap.toMatrixAlgEquiv_apply,restore,AlgEquiv.apply_symm_apply]
  rfl

theorem restore_wt (n : ℤ) (z : Plain k I) : wt n (restore n z) := by
  intro i j
  change Mono (n+len I i-len I j) (coeffs (restore n z) i j)
  rw [restore_coeffs]
  exact entry_grade _ _

#print axioms entry_invert
#print axioms restore_wt
end KoszulModel
end HExt
end HigherReconstruction.Characteristic.K
