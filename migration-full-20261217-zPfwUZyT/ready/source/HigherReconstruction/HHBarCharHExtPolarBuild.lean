import HigherReconstruction.HHBarCharHExtPolarOrder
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

def prepared (T : Finset I) (y w : J → I) (o : Option I)
    (r : Rest (axes y w o) → P k (Rest (axes y w o))) := adapt T (raw y w o r)

theorem erase_comm (T U : Finset I) (x : P k I) :
    FormalCoordinateErasure.erase T (FormalCoordinateErasure.erase U x) =
      FormalCoordinateErasure.erase U (FormalCoordinateErasure.erase T x) := by
  simp only [FormalCoordinateErasure.erase,rescale_rescale]
  rw [mul_comm]

theorem high (d : Deep r) (T : Finset I) (hi : i ∉ axes y w o) :
    prepared T y w o r i ∈ IsLocalRing.maximalIdeal (P k I) ^ 2 := by
  rw [prepared,adapt,raw_rest hi]
  split
  · exact Ideal.zero_mem _
  · exact erase_inline_order T (d _)

namespace Coordinates
variable [CharZero k] (P0 : Coordinates y w o)
    (hm : Flow.Maximal T (splitF y w o h))
include P0 hm

theorem blocks (r : Rest (axes y w o) → P k (Rest (axes y w o))) :
    Blocks T (prepared T y w o r) y w := by
  refine ⟨fun j => P0.axes_off hm.1 (right_ax j),P0.apart,P0.right,?_,?_⟩
  · intro j
    rw [prepared,adapt,if_neg (P0.axes_off hm.1 (left_ax j)),P0.raw_left,
      erase_X,if_neg (P0.axes_off hm.1 (right_ax j))]
  · intro j
    rw [prepared,adapt,if_neg (P0.axes_off hm.1 (right_ax j)),P0.raw_right,map_zero]

theorem layout (r : Rest (axes y w o) → P k (Rest (axes y w o))) :
    Layout (P0.blocks hm r) o := by
  constructor
  · intro i e
    have u := P0.axes_off hm.1 (sq_ax e)
    rw [prepared,adapt,if_neg u,P0.raw_square r e,erase_X,if_neg u]
  · intro i hi j hj
    rw [prepared,adapt,raw_rest hj]
    split
    · exact map_zero _
    · rw [erase_comm,erase_inline hi]

theorem normal (d : Deep r) :
    PointRecovery.Corner.Normal o y w (prepared T y w o r) := by
  constructor
  · intro j e
    refine ⟨?_,1,one_ne_zero,?_⟩
    · rintro ⟨s,rfl⟩
      exact P0.noRight s e
    · rw [(P0.layout hm r).square _ e,one_smul]
  · intro j hy hw ho
    apply high d
    rw [mem_axes]
    rintro (⟨s,rfl⟩|⟨s,rfl⟩|e)
    · exact hy ⟨s,rfl⟩
    · exact hw ⟨s,rfl⟩
    · exact ho e

theorem origin (d : Deep r) (i : I) :
    prepared T y w o r i ∈ IsLocalRing.maximalIdeal (P k I) := by
  by_cases e : i ∈ axes y w o
  · rcases mem_axes.mp e with ⟨j,rfl⟩ | ⟨j,rfl⟩ | hs
    · rw [(P0.blocks hm r).col]; exact in_max (constantCoeff_X _)
    · rw [(P0.blocks hm r).zero]; exact Ideal.zero_mem _
    · rw [(P0.layout hm r).square _ hs]; exact in_max (constantCoeff_X _)
  exact Ideal.pow_le_self (by decide : 2 ≠ 0) (high d T e)

theorem nonlinear (hr : Splits h r) (d : Deep r) :
    splitF y w o h ∈ IsLocalRing.maximalIdeal (P k I) ^ 2 := by
  rw [← adapt_splits hm.1 (raw_split hr),sq]
  exact Ideal.sum_mem _ fun i _ =>
    Ideal.mul_mem_mul (in_max (constantCoeff_X i)) (P0.origin hm d i)

#print axioms normal
#print axioms nonlinear
#print axioms layout
end Coordinates
end Polar
end HExt
end HigherReconstruction.Characteristic.K
