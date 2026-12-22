import HigherReconstruction.DiagonalJetOrder
import HigherReconstruction.DiagonalStrictUnit
import HigherReconstruction.HHBarCharLemma23

/-!
# The characteristic values read directly at the empty tensor

No new section or quotient is assumed. Evaluation of the actual two-letter
homotopy below will yield the derivation formula modulo primitive boundaries.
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

structure Chart (T : Finset I) (b : I → P k I) where
  F : P k I
  hb : Splits F b
  h : F ∈ IsLocalRing.maximalIdeal (P k I) ^ 2
  ad : Adapted T b
  hm : Flow.Maximal T F

def sample (k : Type*) [Field k] (T : Finset I) : Co k (Index k T) →+ End k I where
  toFun x := small k I (decode k T (x 1))
  map_add' x y := by rw [LinearMap.add_apply,map_add,map_add]
  map_zero' := by rw [LinearMap.zero_apply,map_zero,map_zero]

omit [CharZero k] [DecidableEq I] in
theorem small_factor (d : k) (v : ordinary k I) :
    small k I (d • v) = atom d • small k I v := by
  rw [coeff_smul,small,change_smul,parameter,origin_single,constantCoeff_C]
  rfl

omit [CharZero k] in
theorem sample_smul (d : k) (f : Co k (Index k T)) :
    sample k T (d • f) = atom d • sample k T f := by
  change small k I (decode k T ((d • f) 1)) = _
  rw [LinearMap.smul_apply,map_smul,small_factor]
  rfl

namespace Chart
variable (C : Chart T b)

def clean : Clean T b := ⟨C.ad,minimal_split C.hb (nonlinear_origin C.h)⟩

def val (p : ℤ) : (source C.ad).bar.HH p →+ End k I :=
  (atOrigin C.ad C.clean p).comp ((source C.ad).bar.chi p).toAddMonoidHom

theorem val_eq (z : (source C.ad).bar.cycles p) :
    C.val p ((source C.ad).bar.cls p z) = sample k T (symbol z) := rfl

theorem val_wt (z : (source C.ad).bar.HH p) : wt (p+1) (C.val p z) :=
  atOrigin_wt C.ad C.clean _

theorem val_mem (z : (source C.ad).bar.HH p) : C.val p z ∈ central k T :=
  (exact_image C.ad C.hb C.h C.hm p _).mp ⟨z,rfl⟩

theorem val_E (z : (source C.ad).bar.HH p) : C.val p z ∈ Ef 0 := central_mem (C.val_mem z)

theorem val_unit : C.val (-1) (strictOne C.ad) = 1 :=
  atOrigin_section C.ad C.clean (p:=-1) (one_mem (central k T)) (one_weight k I)

theorem sample_exact (h : f ∈ exacts (source C.ad) p) :
    sample k T f = 0 := by
  obtain ⟨z,hz,rfl⟩ := h
  change sample k T (symbol z) = _
  rw [← C.val_eq,(DiagonalBar.Ordered.symbol_exact z).mp ⟨z,hz,rfl⟩,map_zero]

theorem sample_product (dx : decode k T x = includeC k I u) (f : Co k (Index k T)) :
    sample k T (((source C.ad).mul x).comp f) = u * sample k T f := by
  change small k I (decode k T (product k T x (f 1))) = u * small k I (decode k T (f 1))
  rw [decode_mul,dx,map_mul,section_C]

#print axioms val_mem
#print axioms val_unit
#print axioms sample_exact
#print axioms sample_product
end Chart
end FirstJet
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
