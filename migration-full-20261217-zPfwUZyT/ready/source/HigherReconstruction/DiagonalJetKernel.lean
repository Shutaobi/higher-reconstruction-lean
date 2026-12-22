import HigherReconstruction.DiagonalJetBilinear
import HigherReconstruction.DiagonalJetAction
import HigherReconstruction.DiagonalJetDirection

/-!
# Split off strict characteristic values, then use the true Lie kernel

This yields the exact two-term matrix evaluation formula for any two
homogeneous cochains. No bracket or characteristic compatibility is assumed.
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

def strict (x : (source C.ad).bar.HH p) : (source C.ad).bar.cycles p :=
  sectionCycle C.ad (C.val_mem x) (C.val_wt x)

theorem strict_eq (x : (source C.ad).bar.HH p) : C.val p ((source C.ad).bar.cls p (C.strict x)) = C.val p x :=
  atOrigin_section C.ad C.clean (C.val_mem x) (C.val_wt x)

theorem difference (x : (source C.ad).bar.cycles p) :
    (source C.ad).bar.chi p ((source C.ad).bar.cls p (x - C.strict ((source C.ad).bar.cls p x))) = 0 := by
  apply (atOrigin_injective C.ad C.clean p)
  rw [map_zero]
  change C.val p ((source C.ad).bar.cls p _) = _
  rw [(source C.ad).bar.after_sub p (C.val p), C.strict_eq,sub_self]

def pair (x : (source C.ad).bar.cycles p) (y : (source C.ad).bar.cycles q) :=
  C.val (p+q) ((source C.ad).bar.cls (p+q) ((source C.ad).bar.chainBracket p q x y))

theorem pair_bracket (x : (source C.ad).bar.cycles p) (y : (source C.ad).bar.cycles q) :
    C.pair x y = C.val (p+q) ((source C.ad).bar.bracket p q ((source C.ad).bar.cls p x) ((source C.ad).bar.cls q y)) := rfl

theorem swap (x : (source C.ad).bar.cycles p) (y : (source C.ad).bar.cycles q) :
    C.pair x y = -(atom (koszulSign k (p*q)) • C.pair y x) := by
  rw [pair,pair,C.val_eq,C.val_eq,DiagonalBar.symbol,DiagonalBar.symbol,
    AlgebraBar.chainBracket_val,AlgebraBar.chainBracket_val,comm_flip p q,
    LinearMap.comp_neg,LinearMap.comp_smul,map_neg,sample_smul]

theorem strict_right (x : (source C.ad).bar.cycles p) (y : (source C.ad).bar.HH q) :
    C.pair x (C.strict y) = C.act x (C.val q y) :=
  (C.act_eval x (C.val_mem y) (C.val_wt y)).symm

theorem split_pair (x : (source C.ad).bar.cycles p) (y : (source C.ad).bar.cycles q) :
    C.pair x y = C.pair x (C.strict ((source C.ad).bar.cls q y)) + C.pair (C.strict ((source C.ad).bar.cls p x)) y := by
  let a := C.strict ((source C.ad).bar.cls p x)
  let d := C.strict ((source C.ad).bar.cls q y)
  have h : C.pair (x-a) (y-d) = 0 := by
    rw [C.pair_bracket]
    exact (congrArg (atOrigin C.ad C.clean (p+q))
      ((source C.ad).bar.kernel_closed (C.difference x) (C.difference y))).trans (map_zero _)
  have e : C.pair a d = 0 := by
    rw [C.pair_bracket]
    exact (congrArg (C.val (p+q)) (section_bracket C.ad (C.val_mem ((source C.ad).bar.cls p x)) (C.val_wt ((source C.ad).bar.cls p x))
      (C.val_mem ((source C.ad).bar.cls q y)) (C.val_wt ((source C.ad).bar.cls q y)))).trans (map_zero _)
  have t : C.pair (x-a) (y-d) =
      (C.pair x y - C.pair x d) - (C.pair a y - C.pair a d) :=
    (source C.ad).bar.difference p q (C.val (p+q)) x a y d
  rw [t,e,sub_zero,sub_eq_zero] at h
  exact (sub_eq_iff_eq_add'.mp h)

theorem evaluated (x : (source C.ad).bar.cycles p) (y : (source C.ad).bar.cycles q) :
    C.pair x y = C.act x (C.val q ((source C.ad).bar.cls q y)) -
      atom (koszulSign k (p*q)) • C.act y (C.val p ((source C.ad).bar.cls p x)) := by
  rw [C.split_pair x y,C.strict_right,C.swap (C.strict _),C.strict_right,sub_eq_add_neg]

#print axioms difference
#print axioms swap
#print axioms split_pair
#print axioms evaluated
end Chart
end FirstJet
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
