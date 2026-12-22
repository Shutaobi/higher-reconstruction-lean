import HigherReconstruction.DiagonalJetSample

/-!
# Unary evaluation on central inputs, in the literal operator algebra

A linear left inverse is used solely to write this map on the ambient vector
space. On every homogeneous central matrix it is forced to be the canonical
arity-zero representative. The continuation away from those matrices plays
no role in any identity.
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

def leftInv (k : Type*) [Field k] (T : Finset I) :=
  Classical.choose ((decode k T).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr injective))

def arg (k : Type*) [Field k] (T : Finset I) : End k I →+ L k T :=
  (leftInv k T).toAddMonoidHom.comp (includeC k I).toAddMonoidHom

omit [CharZero k] in
theorem arg_eq (h : decode k T x = includeC k I u) : arg k T u = x := by
  change leftInv k T (includeC k I u) = _
  rw [←h]
  exact LinearMap.congr_fun (Classical.choose_spec
    ((decode k T).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr injective))) x

omit [CharZero k] in
theorem arg_smul (d : k) (u : End k I) : arg k T (atom d • u) = d • arg k T u := by
  have e : includeC k I (atom d • u) = d • includeC k I u := by
    rw [includeC,change_smul,coeff_smul]
    have r : residueSection k I (atom d) = parameter I d :=
      AddMonoidAlgebra.mapRangeRingHom_single _ _ _
    rw [r]
  change leftInv k T (includeC k I (atom d • u)) = d • leftInv k T (includeC k I u)
  rw [e,map_smul]

namespace Chart
variable (C : Chart T b)

def act (z : (source C.ad).bar.cycles p) : End k I →+ End k I where
  toFun u := small k I (decode k T (symbol z (BarTriangular.letter (arg k T u))))
  map_add' u v := by rw [map_add,map_add,map_add,map_add,map_add]
  map_zero' := by rw [map_zero,map_zero,map_zero,map_zero,map_zero]

theorem act_smul (z : (source C.ad).bar.cycles p) (d : k) (u : End k I) :
    C.act z (atom d • u) = atom d • C.act z u := by
  change small k I (decode k T (symbol z (BarTriangular.letter (arg k T (atom d • u))))) = _
  rw [arg_smul,map_smul,map_smul,map_smul,small_factor]
  rfl

theorem act_insert (z : (source C.ad).bar.cycles p) (s : ℤ) (dx : decode k T x = includeC k I u) :
    sample k T (DiagonalBar.Ordered.insert g s x (symbol z)) = C.act z u := by
  change small k I (decode k T (symbol z (put g s x 1))) =
    small k I (decode k T (symbol z (BarTriangular.letter (arg k T u))))
  rw [arg_eq dx,put_one]

theorem act_eval (z : (source C.ad).bar.cycles p) (hu : u ∈ central k T) (hw : wt (s+1) u) :
    C.act z u = C.val (p+s)
      ((source C.ad).bar.bracket p s ((source C.ad).bar.cls p z) ((source C.ad).bar.cls s (sectionCycle C.ad hu hw))) := by
  rw [← C.act_insert z s (decode_center hu hw),
    insert_symbol z (sectionCycle C.ad hu hw).property,AlgebraBar.bracket_mk,C.val_eq]
  rfl

theorem act_mem (z : (source C.ad).bar.cycles p) (hu : u ∈ central k T) (hw : wt (s+1) u) :
    C.act z u ∈ central k T := by
  rw [C.act_eval z hu hw]
  exact C.val_mem _

theorem act_wt (z : (source C.ad).bar.cycles p) (hu : u ∈ central k T) (hw : wt (s+1) u) :
    wt (p+s+1) (C.act z u) := by
  rw [C.act_eval z hu hw]
  exact C.val_wt _

#print axioms arg_smul
#print axioms act_smul
#print axioms act_eval
#print axioms act_mem
#print axioms act_wt
end Chart
end FirstJet
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
