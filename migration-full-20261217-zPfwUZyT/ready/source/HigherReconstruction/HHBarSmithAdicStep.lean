import HigherReconstruction.HHBarSmithAdicDefect
import HigherReconstruction.HHBarSmithAdicPrimitive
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
/-! Killing the obstruction one degree at a time. A correction of
order n+1 increases the order of the defect from n+2 to n+3. -/
variable [CharZero k]
namespace Starts
variable (ha : Starts F a) (ht : Starts F t)
include ha ht

theorem improve (e : parity u = u) (h : High (1+n) (defect a t u)) :
    ∃ v : Plain k I, parity v = v ∧ High n (v-u) ∧ High (1+n+1) (defect a t v) := by
  have v : parity (cut (1+n) (defect a t u)) = -cut (1+n) (defect a t u) := by
    rw [← cut_parity,defect_odd ha ht e,map_neg]
  obtain ⟨z,p,q,r⟩ := primitive v (closes ha ht h e) (cut_twice _ _)
  refine ⟨u-z,by rw [map_sub,e,p],?_,?_⟩
  · rw [show u-z-u = 0-z by abel]
    exact (High.zero n).sub q
  · rw [defect_sub]
    apply (h.sub (at_order ha ht q)).step
    rw [map_sub,face ha ht q]
    have c := cut_delta (homogeneous_L (k:=k) (I:=I)) n z
    rw [CompletedDiagonalOperators.delta_apply,p,r,cut_twice,
      CompletedDiagonalOperators.delta_apply,← cut_parity,p] at c
    rw [← c,sub_self]

end Starts
#print axioms Starts.improve
end SmithAdic
end KoszulModel
end HExt
end HigherReconstruction.Characteristic.K
