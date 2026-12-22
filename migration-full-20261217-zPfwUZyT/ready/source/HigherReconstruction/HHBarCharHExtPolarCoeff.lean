import HigherReconstruction.HHBarCharHExtPolarRaw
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

theorem left_ax (j : J) : y j ∈ axes y w o := mem_axes.mpr (.inl ⟨j,rfl⟩)
theorem right_ax (j : J) : w j ∈ axes y w o := mem_axes.mpr (.inr (.inl ⟨j,rfl⟩))
theorem sq_ax (e : some i=o) : i ∈ axes y w o := mem_axes.mpr (.inr (.inr e))

theorem column_off (hy : ∀ j, i ≠ y j) : columns k y w i = 0 :=
  Finset.sum_eq_zero fun j _ => if_neg (hy j)

theorem raw_rest (hi : i ∉ axes y w o) :
    raw y w o r i = inlineP k (axes y w o) (r ⟨i,hi⟩) := by
  have hy : ∀ j, i ≠ y j := by
    rintro j rfl
    exact hi (left_ax j)
  rw [raw,column_off hy,tab,if_neg (fun e => hi (sq_ax e)),zero_add,zero_add,tail,dif_pos hi]

namespace Coordinates
variable (P0 : Coordinates y w o)
include P0

theorem raw_left (r : Rest (axes y w o) → P k (Rest (axes y w o))) (j : J) :
    raw y w o r (y j) = X (w j) := by
  rw [raw,tab,if_neg (P0.noLeft j),tail,dif_neg (not_not.mpr (left_ax j)),
    add_zero,add_zero,columns,Finset.sum_eq_single j]
  · rw [if_pos rfl]
  · intro l _ hl;rw [if_neg (fun e => hl (P0.left e.symm))]
  · simp

theorem raw_right (r : Rest (axes y w o) → P k (Rest (axes y w o))) (j : J) :
    raw y w o r (w j) = 0 := by
  rw [raw,column_off (fun t => Ne.symm (P0.apart t j)),tab,if_neg (P0.noRight j),tail,
    dif_neg (not_not.mpr (right_ax j)),zero_add,zero_add]

theorem raw_square (r : Rest (axes y w o) → P k (Rest (axes y w o))) (e : some i=o) :
    raw y w o r i = X i := by
  have hy : ∀ j, i ≠ y j := fun j q => P0.noLeft j ((congrArg some q).symm.trans e)
  rw [raw,column_off hy,tab,if_pos e,tail,dif_neg (not_not.mpr (sq_ax e)),zero_add,add_zero]

#print axioms raw_square
#print axioms raw_left
end Coordinates
end Polar
end HExt
end HigherReconstruction.Characteristic.K
