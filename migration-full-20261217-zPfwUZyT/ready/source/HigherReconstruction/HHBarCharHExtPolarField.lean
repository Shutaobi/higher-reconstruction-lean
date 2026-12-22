import HigherReconstruction.HHBarCharHExtPolarGrowth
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

theorem quadratic_order (k : Type*) [Field k] (o : Option I) :
    quadratic k o ∈ IsLocalRing.maximalIdeal (P k I)^2 := by
  cases o with
  | none => exact Ideal.zero_mem _
  | some i =>
    rw [quadratic,sq]
    exact Ideal.mul_mem_mul (in_max (constantCoeff_X _)) (in_max (constantCoeff_X _))

theorem order (d : h ∈ IsLocalRing.maximalIdeal (P k (Rest (axes y w o)))^3) :
    splitF y w o h ∈ IsLocalRing.maximalIdeal (P k I)^2 := by
  refine Ideal.add_mem _ (Ideal.add_mem _ ?_ (quadratic_order k o)) ?_
  · rw [sq]
    exact Ideal.sum_mem _ fun j _ =>
      Ideal.mul_mem_mul (in_max (constantCoeff_X _)) (in_max (constantCoeff_X _))
  · refine map_order (inlineP k (axes y w o)).toRingHom ?_
      (Ideal.pow_le_pow_right (by decide : 2 ≤ 3) d)
    intro i
    change constantCoeff (inlineP k _ (X i)) = 0
    rw [inlineP,substAlgHom_X,variablesIn,constantCoeff_X]

theorem Coordinates.residual_axis [CharZero k] (P0 : Coordinates y w o)
    (d : h ∈ IsLocalRing.maximalIdeal (P k (Rest (axes y w o)))^3)
    {D : FieldD k I} (v : D (X i) = 1) {a : P k I}
    (logF : D (splitF y w o h) = a * splitF y w o h) :
    i ∉ axes y w o := by
  intro hi
  rcases mem_axes.mp hi with ⟨j,rfl⟩ | ⟨j,rfl⟩ | hs
  · have r := D_gradient D (coordDeriv (R:=k) (w j)) (order d) logF
    rw [P0.right_D,v,map_one] at r
    exact one_ne_zero r
  · have r := D_gradient D (coordDeriv (R:=k) (y j)) (order d) logF
    rw [P0.left_D,v,map_one] at r
    exact one_ne_zero r
  · have r := D_gradient D (coordDeriv (R:=k) i) (order d) logF
    rw [P0.sq_D h hs,map_add,v,map_add,map_one] at r
    exact two_ne_zero (one_add_one_eq_two.symm.trans r)

abbrev restrictD (S : Finset I) (D : FieldD k I) : FieldD k (Rest S) :=
  pullD (inlineP k S) (shrinkP k S) shrink_inline D

theorem restrictD_X {S : Finset I} (D : FieldD k I) (i : Rest S) :
    restrictD S D (X i) = shrinkP k S (D (X i.val)) := by
  rw [restrictD,pull_apply,inlineP,substAlgHom_X,variablesIn]

theorem shrink_D_quad (D : FieldD k I) {S : Finset I} (e : ∀ i, some i=o → i∈S) :
    shrinkP k S (D (quadratic k o)) = 0 := by
  cases o with
  | none => rw [quadratic,map_zero,map_zero]
  | some i =>
    rw [quadratic,D.leibniz,smul_eq_mul,map_add,map_mul,shrink_x k (e i rfl),
      zero_mul,zero_add]

theorem restrictD_log (D : FieldD k I) {a : P k I}
    (logF : D (splitF y w o h) = a * splitF y w o h) :
    restrictD (axes y w o) D h = shrinkP k (axes y w o) a * h := by
  have e := congrArg (shrinkP k (axes y w o)) logF
  rw [map_mul,shrinkF,splitF,map_add,map_add,map_add,map_add,map_sum,map_sum,
    shrink_D_quad D (fun i hi => sq_ax hi),Finset.sum_eq_zero,zero_add,zero_add] at e
  · exact e
  · intro j _
    rw [D.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,shrink_x k (left_ax j),
      shrink_x k (right_ax j),zero_mul,zero_mul,zero_add]

#print axioms Coordinates.residual_axis
#print axioms restrictD_log
end Polar
end HExt
end HigherReconstruction.Characteristic.K
