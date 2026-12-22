import HigherReconstruction.HHBarSmithAdicStep
import HigherReconstruction.HHBarSmithAdicUnit
import HigherReconstruction.HHBarSmithAdicLimit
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
/-! Construct the formal limit by taking the first stable coefficient
at each multiindex. The limit is an actual even closed unit, equal to the
identity modulo the variable ideal. -/
variable [CharZero k]
namespace Starts
variable (ha : Starts F a) (ht : Starts F t)
include ha ht

theorem approximants :
    ∃ f : ℕ → Plain k I, f 0 = 1 ∧ Approx f ∧ (∀ n, parity (f n) = f n) ∧
      ∀ n, High (n+2) (defect a t (f n)) := by
  let S (n : ℕ) := {v : Plain k I // parity v = v ∧ High (n+2) (defect a t v)}
  have h (n : ℕ) (x : S n) :
      ∃ y : S (n+1), High (n+1) (y.val-x.val) := by
    have h' : High (1+(n+1)) (defect a t x.val) := x.property.2.mono (by omega)
    obtain ⟨y,e,p,q⟩ := improve ha ht x.property.1 h'
    rw [show 1+(n+1)+1 = (n+1)+2 by omega] at q
    exact ⟨⟨y,e,q⟩,p⟩
  let s : (n : ℕ) → S n := Nat.rec (motive:=S)
    ⟨1,map_one _,initial ha ht⟩ (fun n x => (h n x).choose)
  exact ⟨fun n => (s n).val,rfl,fun n => (h n (s n)).choose_spec,
    fun n => (s n).property.1,fun n => (s n).property.2⟩

theorem solve :
    ∃ c : (Plain k I)ˣ, parity c.val = c.val ∧ reduce k I c.val = 1 ∧ c.val*t = a*c.val := by
  obtain ⟨f,h,e,p,q⟩ := approximants ha ht
  have o := e.origin h
  obtain ⟨c,hc⟩ := isUnit_at_origin o
  refine ⟨c,by rw [hc]; exact Approx.even p,by rw [hc]; exact o,?_⟩
  rw [hc]
  symm
  apply sub_eq_zero.mp
  change defect a t (limit f) = 0
  apply SmithAdic.ext
  intro n
  have u := at_order ha ht (e.difference n)
  rw [defect_sub] at u
  have y := u n (by omega)
  rw [map_sub,q n n (by omega),sub_zero] at y
  exact y.trans (map_zero (cut n)).symm

end Starts
#print axioms Starts.approximants
#print axioms Starts.solve
end SmithAdic
end KoszulModel
end HExt
end HigherReconstruction.Characteristic.K
