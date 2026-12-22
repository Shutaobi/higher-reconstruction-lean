import HigherReconstruction.HHBarCharHExtPolarDeriv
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

open Axis.Residual Axis.Residual.Small PointRecovery.Corner PointRecovery.Morita
open FormalShiftDerivatives Axis.MatrixBar.FirstJet

namespace Polar
variable [Fintype J] {y w : J → I} {o : Option I} {T : Finset I} {i : I}

variable {r : Rest (axes y w o) → P k (Rest (axes y w o))}
    {h : P k (Rest (axes y w o))}

section Order
variable {I' : Type*} [Fintype I'] [DecidableEq I'] (f : P k I →+* P k I')
    (zero : ∀ i, constantCoeff (f (X i)) = 0)
include zero

theorem map_max {x : P k I} (hx : x ∈ IsLocalRing.maximalIdeal (P k I)) :
    f x ∈ IsLocalRing.maximalIdeal (P k I') := by
  obtain ⟨a,e⟩ := exists_splitting x (maximal_zero hx)
  apply in_max
  rw [← e,map_sum,map_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [map_mul,map_mul,zero i,zero_mul]

theorem map_order {x : P k I} {n : ℕ} (hx : x ∈ IsLocalRing.maximalIdeal (P k I) ^ n) :
    f x ∈ IsLocalRing.maximalIdeal (P k I') ^ n := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ] at hx ⊢
    refine Submodule.mul_induction_on (C:=fun z => f z ∈
       IsLocalRing.maximalIdeal (P k I') ^ n * IsLocalRing.maximalIdeal (P k I')) hx ?_ ?_
    · intro z hz t ht
      rw [map_mul]
      exact Ideal.mul_mem_mul (ih hz) (map_max f zero ht)
    · intro z t hz ht
      rw [map_add]
      exact Ideal.add_mem _ hz ht
end Order

theorem erase_inline_order {S : Finset I} (T : Finset I) {x : P k (Rest S)} {n : ℕ}
    (hx : x ∈ IsLocalRing.maximalIdeal (P k (Rest S)) ^ n) :
    FormalCoordinateErasure.erase T (inlineP k S x) ∈ IsLocalRing.maximalIdeal (P k I) ^ n := by
  apply map_order (FormalCoordinateErasure.erase T) (fun i => by rw [erase_X];split <;> simp)
  refine map_order (inlineP k S).toRingHom ?_ hx
  intro i
  change constantCoeff (inlineP k S (X i)) = 0
  rw [inlineP,substAlgHom_X,variablesIn,constantCoeff_X]

theorem shrink_x (k : Type*) [Field k] {S : Finset I} (hi : i ∈ S) :
    shrinkP k S (X i) = 0 := by
  rw [shrinkP,substAlgHom_X,variablesOut,dif_neg (not_not.mpr hi)]

theorem shrink_quad (k : Type*) [Field k] {S : Finset I} (e : ∀ i, some i=o → i ∈ S) :
    shrinkP k S (quadratic k o) = 0 := by
  cases o with
  | none => rw [quadratic,map_zero]
  | some i => rw [quadratic,map_mul,shrink_x k (e i rfl),zero_mul]

theorem shrinkF (h : P k (Rest (axes y w o))) :
    shrinkP k (axes y w o) (splitF y w o h) = h := by
  rw [splitF,map_add,map_add,map_sum,shrink_inline,shrink_quad k (fun i hi => sq_ax hi),
    Finset.sum_eq_zero,zero_add,zero_add]
  intro j _
  rw [map_mul,shrink_x k (left_ax j),zero_mul]

theorem simple_split (hb : Splits (splitF y w o h) b) :
    Splits h (Layout.simple b y w o) := by
  have a := residual_split (axes y w o) hb
  rw [shrinkF] at a
  exact a

#print axioms erase_inline_order
#print axioms simple_split
end Polar
end HExt
end HigherReconstruction.Characteristic.K
