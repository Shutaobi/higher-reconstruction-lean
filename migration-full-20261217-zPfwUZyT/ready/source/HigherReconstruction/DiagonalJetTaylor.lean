import HigherReconstruction.DiagonalJetTwist
import HigherReconstruction.DiagonalJetIntegral
import HigherReconstruction.DiagonalJetLinearity

/-!
# Only the first commutator of a cubic central twist can affect the leading term.
The linear derivative vanishes on every adjoint image, including higher ones.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone DiagonalRegularCoefficients
open BarTriangular BarCoderivation BarDesuspension HHBarMap
open DiagonalBar (Frame)
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I} {T : Finset I} {F : P k I} {p q : ℤ}
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 125000
open FormalCoordinateErasure FormalSeriesPartial
namespace FirstJet
variable {m n : ℕ} {s : ℤ} {u v : End k I}
local notation "Ef" => Point.E (omitted0 k T)
local notation "em" => omitted0 k T
open DiagonalBar (Co symbol)
open DiagonalBar.Ordered (exacts insert_symbol homotopy_exact)
variable [CharZero k] {x y : L k T} {r t : ℤ} {f : Co k (Index k T)}
namespace Chart
variable (C : Chart T b)
set_option maxRecDepth 4000
variable (W : Potential k T)

theorem J_zero (x : (source C.ad).bar.HH (-1)) :
    C.J ((source C.ad).bar.ad (C.liftOdd W) (-1) x) = 0 :=
  C.permanent W.support W.weight (Point.decrease em (by decide) W.order) x

theorem transform_jac (x : (source C.ad).bar.HH (-1)) :
    C.J (C.transform W (-1) x) = C.J x := by
  funext i
  rw [← C.jfun_val,transform_eq,AlgebraBar.first_order _ (C.lift_expires W),map_add,map_sub,
    C.jfun_val,C.jfun_val,C.J_zero,Pi.zero_apply,sub_zero,map_sum]
  suffices (∑ n ∈ Finset.range (Fintype.card T/2-1), C.jfun i
      (((-1:k)^(n+2) / ((n+2).factorial:k)) •
        (⇑((source C.ad).bar.ad (C.liftOdd W) (-1)))^[n+2] x)) = 0 by rw [this,add_zero]
  apply Finset.sum_eq_zero
  intro n _
  rw [map_smul,Function.iterate_succ_apply',C.jfun_val,C.J_zero,Pi.zero_apply,smul_zero]

theorem higher (h : W.op ∈ Ef m) (x : (source C.ad).bar.HH (-1)) (n : ℕ) :
    C.val (-1) ((⇑((source C.ad).bar.ad (C.liftOdd W) (-1)))^[n+2] x) ∈ Ef m := by
  rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
  have t := C.ad_leading W.support W.weight h
    ((source C.ad).bar.ad (C.liftOdd W) (-1) ((⇑((source C.ad).bar.ad (C.liftOdd W) (-1)))^[n] x))
  rw [C.J_zero,direction_zero,sub_zero] at t
  exact t

theorem transform_leading (h : W.op ∈ Ef m) (x : (source C.ad).bar.HH (-1)) :
    C.val (-1) (C.transform W (-1) x) -
      (C.val (-1) x - direction (C.J x) W.op) ∈ Ef m := by
  have t : C.val (-1) (∑ n ∈ Finset.range (Fintype.card T/2-1),
      ((-1:k)^(n+2) / ((n+2).factorial:k)) • (⇑((source C.ad).bar.ad (C.liftOdd W) (-1)))^[n+2] x) ∈ Ef m := by
    rw [map_sum]
    apply Submodule.sum_mem
    intro n _
    rw [C.val_smul]
    exact Submodule.smul_mem _ _ (C.higher W h x n)
  have r := C.ad_leading W.support W.weight h x
  rw [transform_eq,AlgebraBar.first_order _ (C.lift_expires W),map_add,map_sub]
  convert Submodule.sub_mem _ t r using 1
  change _ = _ - (C.val (-1) ((source C.ad).bar.ad (C.liftOdd W) (-1) x) - direction (C.J x) W.op)
  abel

theorem transform_order {x : (source C.ad).bar.HH (-1)} (h : C.val (-1) x ∈ Ef 2) :
    C.val (-1) (C.transform W (-1) x) ∈ Ef 2 := by
  have t := C.transform_leading W W.order x
  have r := Submodule.add_mem _ (Point.decrease em (show 2≤3 by decide) t)
    (Submodule.sub_mem _ h (direction_mem (C.J x) (m:=2) W.order))
  rwa [sub_add_cancel] at r

#print axioms transform_jac
#print axioms higher
#print axioms transform_leading
#print axioms transform_order
end Chart
end FirstJet
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
