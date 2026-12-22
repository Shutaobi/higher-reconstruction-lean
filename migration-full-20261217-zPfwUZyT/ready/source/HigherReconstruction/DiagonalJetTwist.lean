import HigherReconstruction.DiagonalJetAdjoint
import HigherReconstruction.DiagonalExpTaylor
import HigherReconstruction.HHBarCharActualNil

/-! # Cubic odd central endomorphisms and the action of the finite exponential -/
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

structure Potential (k : Type u) [Field k] (T : Finset I) where
  op : End k I
  order : op ∈ Point.E (omitted0 k T) 3
  weight : wt 1 op

instance : Zero (Potential k T) := ⟨⟨0,Submodule.zero_mem _,degree.zero _ _ _⟩⟩
instance : Add (Potential k T) := ⟨fun w z => ⟨w.op+z.op,
  Submodule.add_mem _ w.order z.order,degree.add w.weight z.weight⟩⟩

variable (V W : Potential k T)

omit [CharZero k] [DecidableEq I] in
theorem Potential.support : W.op ∈ central k T := cube_central W.order

namespace Chart
variable (C : Chart T b)
set_option maxRecDepth 3500

def liftOdd (W : Potential k T) : (source C.ad).bar.cycles 0 :=
  C.theta W.support W.weight

theorem lift_strict (W : Potential k T) : (source C.ad).bar.Strict (C.liftOdd W) :=
  C.theta_strict W.support W.weight

theorem lift_expires (W : Potential k T) : (source C.ad).bar.Expires (Fintype.card T) (C.liftOdd W) :=
  O.cubic_expires C.ad W.order W.weight

theorem lift_add (V W : Potential k T) : C.liftOdd (V+W) = C.liftOdd V + C.liftOdd W := by
  have e : centralLetter (p:=0) (V+W).support (V+W).weight =
      centralLetter (p:=0) V.support V.weight + centralLetter (p:=0) W.support W.weight := by
    apply MatrixBar.injective
    rw [decode_center,map_add,decode_center,decode_center]
    exact map_add (includeC k I) _ _
  apply Subtype.ext
  change put g 0 (centralLetter (p:=0) (V+W).support (V+W).weight) =
    put g 0 (centralLetter (p:=0) V.support V.weight) +
      put g 0 (centralLetter (p:=0) W.support W.weight)
  rw [e,DiagonalBar.Ordered.put_add]

theorem lift_zero : C.liftOdd 0 = 0 := by
  have e : (0:Potential k T)+0=0 := by
    change Potential.mk (0+0) _ _ = Potential.mk 0 _ _
    congr 1
    exact zero_add _
  have h := C.lift_add 0 0
  rw [e] at h
  exact add_left_cancel ((add_zero (C.liftOdd 0)).trans h).symm

def transform (W : Potential k T) (p : ℤ) : Module.End k ((source C.ad).bar.HH p) :=
  (source C.ad).bar.series (Fintype.card T) (C.liftOdd W) p (-1)

theorem transform_zero (x : (source C.ad).bar.HH p) : C.transform 0 p x = x := by
  rw [transform,lift_zero,AlgebraBar.identity_series,LinearMap.id_apply]

theorem transform_eq (W : Potential k T) (x : (source C.ad).bar.HH p) :
    C.transform W p x = (source C.ad).bar.expAt (Fintype.card T) (C.liftOdd W) x (-1) :=
  (source C.ad).bar.series_apply _ _ _ _

theorem transform_add (V W : Potential k T) (x : (source C.ad).bar.HH p) :
    C.transform (V+W) p x = C.transform V p (C.transform W p x) := by
  rw [transform_eq,transform_eq,transform_eq,lift_add]
  exact (source C.ad).bar.exp_join (C.lift_strict V) (C.lift_strict W) (C.lift_expires V) (C.lift_expires W)
    (C.lift_add V W ▸ C.lift_expires (V+W)) x (-1)

theorem transform_bracket (W : Potential k T) (x : (source C.ad).bar.HH p) (y : (source C.ad).bar.HH q) :
    C.transform W (p+q) ((source C.ad).bar.bracket p q x y) =
      (source C.ad).bar.bracket p q (C.transform W p x) (C.transform W q y) := by
  rw [transform_eq,transform_eq,transform_eq]
  exact (source C.ad).bar.exp_bracket (C.lift_expires W) _ _ _

theorem transform_fixed (W : Potential k T) (x : (source C.ad).bar.cycles p) (h : (source C.ad).bar.Strict x) :
    C.transform W p ((source C.ad).bar.cls p x) = (source C.ad).bar.cls p x := by
  rw [transform_eq]
  exact (source C.ad).bar.exp_fixed ((source C.ad).bar.strict_action (C.lift_strict W) h) _ _

#print axioms lift_expires
#print axioms lift_add
#print axioms transform_zero
#print axioms transform_add
#print axioms transform_bracket
#print axioms transform_fixed
end Chart
end FirstJet
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
