import HigherReconstruction.DiagonalJetDirection
import HigherReconstruction.DiagonalJetDerivation

/-!
# Leading term and ordinary filtration bounds on a single Laurent word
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

def jac (z : (source C.ad).bar.cycles (-1)) (i : T) : k := -const k I (C.act z (gen k i))

theorem leading_gen (i : T) :
    C.act z (gen k i) + atom (C.jac z i) • (1 : End k I) ∈ Ef 2 := by
  have h : gen k i ∈ central k T := cube_central (Point.mono_single em i)
  have d : wt ((0:ℤ)+1) (gen k i) := contraction_wt _
  have w := C.act_wt z h d
  rw [add_zero,neg_add_cancel] at w
  rw [jac,atom_neg_smul,← sub_eq_add_neg]
  exact even (C.act_mem z h d) w

theorem odd_gen (i : T) : C.act v₀ (gen k i) ∈ Ef 1 := by
  have h : gen k i ∈ central k T := cube_central (Point.mono_single em i)
  have d : wt ((0:ℤ)+1) (gen k i) := contraction_wt _
  have w := C.act_wt v₀ h d
  rw [zero_add,zero_add] at w
  exact odd (C.act_mem v₀ h d) w

theorem z_word (w : List T) (q : ℤ) (r : k) :
    C.act z (part w q r) + direction (C.jac z) (part w q r) ∈ Ef w.length := by
  induction w with
  | nil =>
    have h := part_wt ([] : List T) q r
    let s := 2*q+(([] : List T).length:ℤ)-1
    have g : wt (s+1) (part ([] : List T) q r) := by rwa [show s+1=2*q+(([] : List T).length:ℤ) by unfold s; omega]
    have d : direction (C.jac z) (part ([] : List T) q r) = 0 := by
      rw [part,Point.mono_nil,map_smul,direction_apply]
      simp only [del,Point.partial_one,smul_zero,Finset.sum_const_zero]
    rw [d,add_zero]
    exact central_mem (C.act_mem z (part_central _ q r) g)
  | cons i w ih =>
    have g : wt (2*q+(w.length:ℤ)-1+1) (part w q r) := by
      rw [sub_add_cancel]; exact part_wt _ _ _
    have a := Point.product em (O.part_member w q r) (C.leading_gen z i)
    have b := Point.product em (Point.mono_single em i) ih
    rw [part_rule,O.part_cons,C.order_z z i (part_central w q r) g,List.length_cons]
    have e : part w q r * C.act z (gen k i) - gen k i * C.act z (part w q r) +
        (atom (C.jac z i) • part w q r - gen k i * direction (C.jac z) (part w q r)) =
        part w q r * (C.act z (gen k i) + atom (C.jac z i) • 1) -
          gen k i * (C.act z (part w q r) + direction (C.jac z) (part w q r)) := by
      rw [mul_add,mul_add,mul_smul_comm,mul_one]
      abel
    change part w q r * C.act z (gen k i) - gen k i * C.act z (part w q r) +
      (atom (C.jac z i) • part w q r - gen k i * direction (C.jac z) (part w q r)) ∈ _
    rw [e]
    exact Submodule.sub_mem _ (Point.decrease em (by omega) a) (Point.decrease em (by omega) b)

#print axioms leading_gen
#print axioms odd_gen
#print axioms z_word
end Chart
end FirstJet
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
