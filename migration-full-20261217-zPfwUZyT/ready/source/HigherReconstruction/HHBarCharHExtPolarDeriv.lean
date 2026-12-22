import HigherReconstruction.HHBarCharHExtPolarCoeff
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

theorem quad_off (k : Type*) [Field k] (e : some i ≠ o) :
    coordDeriv (R:=k) i (quadratic k o) = 0 := by
  cases o with
  | none => rw [quadratic,map_zero]
  | some j =>
    have d : i ≠ j := fun s => e (congrArg some s)
    simp [quadratic,Derivation.leibniz,coord_X,d]

theorem inline_D {S : Finset I} (e : i ∈ S) (h : P k (Rest S)) :
    coordDeriv (R:=k) i (inlineP k S h) = 0 :=
  free_derivative (erase_inline e h) (Finset.mem_singleton_self _)

theorem x_ne (k : Type*) [Field k] (i : I) : (X i : P k I) ≠ 0 := by
  intro e
  have s := congrArg (coordDeriv (R:=k) i) e
  rw [coord_X,if_pos rfl,map_zero] at s
  exact one_ne_zero s

namespace Coordinates
variable (P0 : Coordinates y w o)
include P0

theorem left_D (h : P k (Rest (axes y w o))) (j : J) :
    coordDeriv (R:=k) (y j) (splitF y w o h) = X (w j) := by
  rw [splitF,map_add,map_add,inline_D (left_ax j),quad_off k (P0.noLeft j),
    add_zero,add_zero,map_sum,Finset.sum_eq_single j]
  · simp [Derivation.leibniz,coord_X,P0.apart]
  · intro t _ ht
    have ne : y j ≠ y t := fun e => ht (P0.left e.symm)
    simp [Derivation.leibniz,coord_X,ne,P0.apart]
  · simp

theorem right_D (h : P k (Rest (axes y w o))) (j : J) :
    coordDeriv (R:=k) (w j) (splitF y w o h) = X (y j) := by
  rw [splitF,map_add,map_add,inline_D (right_ax j),quad_off k (P0.noRight j),
    add_zero,add_zero,map_sum,Finset.sum_eq_single j]
  · simp [Derivation.leibniz,coord_X,Ne.symm (P0.apart j j)]
  · intro t _ ht
    have ne : w j ≠ w t := fun e => ht (P0.right e.symm)
    simp [Derivation.leibniz,coord_X,ne,Ne.symm (P0.apart t j)]
  · simp

theorem sq_D (h : P k (Rest (axes y w o))) (e : some i=o) :
    coordDeriv (R:=k) i (splitF y w o h) = X i + X i := by
  have q : coordDeriv (R:=k) i (quadratic k o) = X i + X i := by
    rw [← e]; simp [quadratic,Derivation.leibniz,coord_X]
  rw [splitF,map_add,map_add,inline_D (sq_ax e),q,add_zero,map_sum,Finset.sum_eq_zero,zero_add]
  intro j _
  have ey : i ≠ y j := fun d => P0.noLeft j ((congrArg some d).symm.trans e)
  have ew : i ≠ w j := fun d => P0.noRight j ((congrArg some d).symm.trans e)
  simp [Derivation.leibniz,coord_X,ey,ew]

theorem axes_off [CharZero k] (free : FormalCoordinateErasure.erase T (splitF y w o h) =
    splitF y w o h) (hi : i ∈ axes y w o) : i ∉ T := by
  intro hit
  have e := free_derivative free hit
  rcases mem_axes.mp hi with ⟨j,rfl⟩ | ⟨j,rfl⟩ | hs
  · rw [P0.left_D] at e
    exact x_ne k _ e
  · rw [P0.right_D] at e
    exact x_ne k _ e
  · rw [P0.sq_D h hs] at e
    have s := congrArg (coeff (bump i)) e
    rw [map_add,bump,coeff_index_single_X,if_pos rfl,map_zero] at s
    exact two_ne_zero (one_add_one_eq_two.symm.trans s)

#print axioms axes_off
#print axioms sq_D
end Coordinates
end Polar
end HExt
end HigherReconstruction.Characteristic.K
