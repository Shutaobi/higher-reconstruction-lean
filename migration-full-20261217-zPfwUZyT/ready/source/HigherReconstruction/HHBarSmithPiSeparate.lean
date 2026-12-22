import HigherReconstruction.HHBarSmithPiBase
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
/-! Two u-representatives: disjoint parities cannot cancel, and a
zero residue of an evaluated matrix implies zero residue of *each*
restored representative. These statements use actual entries. -/
namespace SmithPi

theorem restore_add (n : ℤ) (x y : Plain k I) :
    restore n (x+y) = restore n x + restore n y := by
  apply coeffs_ext
  intro r s
  rw [restore_coeffs,add_entry,entry_sum]
  have u := restore_coeffs n x r s
  have v := restore_coeffs n y r s
  rw [← u,← v]
  simp only [coeffs,LinearMap.add_apply,map_add,Finsupp.add_apply]

theorem restore_zero (n : ℤ) : restore n (0 : Plain k I) = 0 := by
  have h := restore_add n (0 : Plain k I) 0
  rw [zero_add] at h
  exact add_left_cancel ((add_zero _).trans h).symm

theorem restore_same (hx : wt n x) : restore n (lower k I x) = x := by
  apply coeffs_ext
  intro r s
  rw [restore_coeffs,lower_entry]
  exact entry_invert (hx r s)

theorem restore_other (hx : wt n x) (h : n%2 ≠ p%2) : restore p (lower k I x) = 0 := by
  apply coeffs_ext
  intro r s
  rw [restore_coeffs,lower_entry]
  have e : Mono (n+len I r-len I s) (coeffs x r s) := hx r s
  rw [entry_other (p:=p+len I r-len I s) e (by omega)]
  simp [coeffs]

theorem separate (hx : wt n x) (hy : wt p y) (h : n%2 ≠ p%2)
    (e : lower k I x + lower k I y = 0) : x=0 ∧ y=0 := by
  have u := congrArg (restore n) e
  have v := congrArg (restore p) e
  rw [restore_add,restore_same hx,restore_other hy (Ne.symm h),add_zero,restore_zero] at u
  rw [restore_add,restore_same hy,restore_other hx h,zero_add,restore_zero] at v
  exact ⟨u,v⟩

theorem restore_residue {z : Plain k I} (h : reduce k I z = 0) (n : ℤ) :
    small k I (restore n z) = 0 := by
  apply coeffs_ext
  intro r s
  have e : constantCoeff (coeffs z r s) = 0 := by rw [← reduce_entry,h];simp [coeffs]
  rw [small_entry,restore_coeffs,restoreEntry]
  split
  · rw [origin_single,e,AddMonoidAlgebra.single_zero]
    simp [coeffs]
  · rw [map_zero]
    simp [coeffs]

#print axioms separate
#print axioms restore_residue
end SmithPi
end KoszulModel
end HExt
end HigherReconstruction.Characteristic.K
