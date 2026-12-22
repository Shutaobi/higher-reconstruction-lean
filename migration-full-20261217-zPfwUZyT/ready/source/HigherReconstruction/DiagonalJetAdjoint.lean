import HigherReconstruction.DiagonalJetEntry
import HigherReconstruction.DiagonalExpLie

/-!
# Twisting and the leading derivative on the actual coordinate classes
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
variable (hu : u ∈ central k T) (hw : wt 1 u)
set_option maxRecDepth 3500

def theta (hu : u ∈ central k T) (hw : wt 1 u) : (source C.ad).bar.cycles 0 :=
  sectionCycle C.ad (p:=0) hu hw

theorem theta_strict : (source C.ad).bar.Strict (C.theta hu hw) :=
  ⟨centralLetter (p:=0) hu hw,rfl⟩

theorem unit_strict (i : T) : (source C.ad).bar.Strict (C.unitVec i) :=
  ⟨centralLetter (p:=0) (gen_mem k i) (contraction_wt i),rfl⟩

theorem val_ad (w : (source C.ad).bar.cycles 0) (x : (source C.ad).bar.cycles p) :
    C.val p ((source C.ad).bar.ad w p ((source C.ad).bar.cls p x)) = C.pair w x := by
  rw [pair,AlgebraBar.ad_mk,C.val_eq,C.val_eq]
  rfl

theorem J_ad (i : T) (x : (source C.ad).bar.HH (-1)) :
    C.J x i = const k I (C.val (-1) ((source C.ad).bar.ad (C.unitVec i) (-1) x)) := by
  obtain ⟨x,rfl⟩ := (source C.ad).bar.cls_surjective (-1) x
  rw [C.val_ad]
  rfl

theorem reduced_ad (x : (source C.ad).bar.cycles p) :
    C.val p ((source C.ad).bar.ad (C.theta hu hw) p ((source C.ad).bar.cls p x)) = -C.act x u := by
  have e : C.pair x (C.theta hu hw) = C.act x u :=
    (C.act_eval x (s:=0) hu hw).symm
  rw [C.val_ad,C.swap,e,zero_mul,sign_zero,atom_one,one_smul]

theorem ad_order (h : u ∈ Ef (m+1)) (x : (source C.ad).bar.HH (-1)) :
    C.val (-1) ((source C.ad).bar.ad (C.theta hu hw) (-1) x) ∈ Ef m := by
  obtain ⟨x,rfl⟩ := (source C.ad).bar.cls_surjective (-1) x
  rw [C.reduced_ad]
  exact Submodule.neg_mem _ (C.z_lower x h hw)

theorem ad_leading (h : u ∈ Ef m) (x : (source C.ad).bar.HH (-1)) :
    C.val (-1) ((source C.ad).bar.ad (C.theta hu hw) (-1) x) -
      direction (C.J x) u ∈ Ef m := by
  obtain ⟨x,rfl⟩ := (source C.ad).bar.cls_surjective (-1) x
  rw [C.reduced_ad,C.jac_actual,
    show -C.act x u - direction (C.jac x) u = -(C.act x u + direction (C.jac x) u) by abel]
  exact Submodule.neg_mem _ (C.z_bound x h hw)

theorem permanent (h : u ∈ Ef 2) (x : (source C.ad).bar.HH (-1)) :
    C.J ((source C.ad).bar.ad (C.theta hu hw) (-1) x) = 0 := by
  funext i
  rw [C.J_ad,(source C.ad).bar.ad_comm (C.unit_strict i) (C.theta_strict hu hw) (-1) x]
  exact const_zero (C.ad_order hu hw (m:=1) h _)

#print axioms reduced_ad
#print axioms ad_order
#print axioms ad_leading
#print axioms permanent
end Chart
end FirstJet
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
