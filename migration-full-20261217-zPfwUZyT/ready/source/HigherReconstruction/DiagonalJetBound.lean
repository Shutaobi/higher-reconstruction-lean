import HigherReconstruction.DiagonalJetProduct

/-!
# Actual evaluation bounds on all homogeneous central matrices, not only
single words. The leading signed derivative uses precisely the Jacobian.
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
local notation "ins" => DiagonalBar.Ordered.insert
variable (z : (source C.ad).bar.cycles (-1)) (v₀ : (source C.ad).bar.cycles 0)

theorem v_word (w : List T) (q : ℤ) (r : k) :
    C.act v₀ (part w q r) ∈ Ef w.length := by
  induction w with
  | nil =>
    have g : wt (2*q+(([] : List T).length:ℤ)-1+1) (part ([] : List T) q r) := by
      rw [sub_add_cancel]; exact part_wt _ _ _
    exact central_mem (C.act_mem v₀ (part_central _ q r) g)
  | cons i w ih =>
    have g : wt (2*q+(w.length:ℤ)-1+1) (part w q r) := by
      rw [sub_add_cancel]; exact part_wt _ _ _
    have a := Point.product em (O.part_member w q r) (C.odd_gen v₀ i)
    have b := Point.product em (Point.mono_single em i) ih
    rw [O.part_cons,C.order_v v₀ i (part_central w q r) g,List.length_cons]
    exact Submodule.sub_mem _ (Point.decrease em (by omega) b) (Submodule.smul_mem _ _ a)

theorem v_bound (hu : u ∈ Ef m) (hw : wt s u) :
    C.act v₀ u ∈ Ef m := by
  refine part_induction (fun x => C.act v₀ x ∈ Ef m) s hu hw ?_ ?_ ?_
  · dsimp only; rw [map_zero]; exact Submodule.zero_mem _
  · intro a b ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
  · intro w q r h _; exact Point.decrease em h (C.v_word v₀ w q r)

theorem z_bound (hu : u ∈ Ef m) (hw : wt s u) :
    C.act z u + direction (C.jac z) u ∈ Ef m := by
  refine part_induction (fun x => C.act z x + direction (C.jac z) x ∈ Ef m) s hu hw ?_ ?_ ?_
  · dsimp only; rw [map_zero,map_zero,zero_add]; exact Submodule.zero_mem _
  · intro a b ha hb
    rw [map_add,map_add,add_add_add_comm]
    exact Submodule.add_mem _ ha hb
  · intro w q r h _; exact Point.decrease em h (C.z_word z w q r)

theorem z_lower (hu : u ∈ Ef (m+1)) (hw : wt s u) :
    C.act z u ∈ Ef m := by
  have h := Submodule.sub_mem (Ef m) (Point.decrease em (Nat.le_succ m) (C.z_bound z hu hw))
    (direction_mem (C.jac z) hu)
  rwa [add_sub_cancel_right] at h

#print axioms v_bound
#print axioms z_bound
#print axioms z_lower
end Chart
end FirstJet
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
