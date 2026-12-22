import HigherReconstruction.D5GeoRankSplit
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
variable {k : Type u} {I : Type v} {J : Type w} [Field k]
    {b : I → P k I} {F : P k I} {n p q : ℤ}
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 125000
variable {R : Type*} [CommRing R]

open Axis.Residual Axis.Residual.Small PointRecovery.Corner PointRecovery.Morita
open FormalShiftDerivatives Axis.MatrixBar.FirstJet

namespace Polar
namespace RankOne
variable [Fintype I] [DecidableEq I]

/-- Extract the linear jet without a coordinate-order estimator. -/
theorem second {t : P k I} (ht : constantCoeff t = 0)
    (h : ∀ j, constantCoeff (coordDeriv (R:=k) j t) = 0) :
    t ∈ IsLocalRing.maximalIdeal (P k I)^2 := by
  obtain ⟨a,e⟩ := exists_splitting t ht
  unfold Splits at e
  rw [← e,sq]
  refine Ideal.sum_mem _ fun i _ => Ideal.mul_mem_mul (in_max (constantCoeff_X i)) (in_max ?_)
  have z := h i
  rw [← e,map_sum,map_sum,Finset.sum_eq_single i] at z
  · simpa [Derivation.leibniz,coord_X] using z
  · intro j _ hj
    simp [Derivation.leibniz,coord_X,Ne.symm hj]
  · simp

/-- Equality of jets of two squares identifies the linear term up to
one common sign, not an unrelated sign on each component. -/
theorem recover_axis [CharZero k] {i : I} {t : P k I} (ht : constantCoeff t = 0)
    (h : F - t^2 ∈ IsLocalRing.maximalIdeal (P k I)^3)
    (s : F - (X i)^2 ∈ IsLocalRing.maximalIdeal (P k I)^3) :
    t - X i ∈ IsLocalRing.maximalIdeal (P k I)^2 ∨
      t + X i ∈ IsLocalRing.maximalIdeal (P k I)^2 := by
  let D := coordDeriv (R:=k) i
  have term (E : FieldD k I) :
      constantCoeff (D t) * constantCoeff (E t) = constantCoeff (E (X i)) := by
    have q := (square_jet D E ht h).symm.trans (square_jet D E (constantCoeff_X i) s)
    have d : D (X i) = 1 := by simp [D,coord_X]
    rw [d,map_one,mul_one,mul_assoc] at q
    exact mul_left_cancel₀ two_ne_zero q
  have sign : constantCoeff (D t) = 1 ∨ constantCoeff (D t) = -1 := by
    have d := term D
    rw [show D (X i) = 1 by simp [D,coord_X],map_one] at d
    have p : (constantCoeff (D t)-1)*(constantCoeff (D t)+1) = 0 := by
      rw [sub_mul,one_mul,mul_add,d,mul_one]
      ring
    rcases mul_eq_zero.mp p with p|p
    · exact Or.inl (sub_eq_zero.mp p)
    · exact Or.inr (eq_neg_of_add_eq_zero_left p)
  rcases sign with p|p
  · left
    refine second (by simp [ht]) fun j => ?_
    have e := term (coordDeriv j)
    rw [p,one_mul] at e
    rw [map_sub,map_sub,e,sub_self]
  · right
    refine second (by simp [ht]) fun j => ?_
    have e := term (coordDeriv j)
    rw [p,neg_one_mul] at e
    rw [map_add,map_add,← e,add_neg_cancel]

variable [Fintype J] (A : Split k I J)

theorem remaining_square [IsEmpty J] {i : I} (o : A.o = some i) :
    A.potential - (X i)^2 ∈ IsLocalRing.maximalIdeal (P k I)^3 := by
  have qo : quadratic k A.o = (X i)^2 := by rw [o,quadratic,sq]
  change (∑ j, (X (A.y j) : P k I) * X (A.w j)) +
    quadratic k A.o + inlineP k _ A.h - _ ∈ _
  rw [Finset.sum_of_isEmpty,zero_add,qo,add_sub_cancel_left]
  refine map_order (inlineP k _).toRingHom ?_ A.order
  intro j
  change constantCoeff (inlineP k _ (X j)) = 0
  rw [inlineP,substAlgHom_X,variablesIn,constantCoeff_X]

theorem axis [CharZero k] {i : I}
    (h : F - (X i)^2 ∈ IsLocalRing.maximalIdeal (P k I)^3)
    (E : P k I ≃ₐ[k] P k I) (move : E F = A.potential) :
    ∃ j, A.o = some j ∧
      (E (X i) - X j ∈ IsLocalRing.maximalIdeal (P k I)^2 ∨
       E (X i) + X j ∈ IsLocalRing.maximalIdeal (P k I)^2) := by
  obtain ⟨em,e⟩ := shape A h E move
  letI := em
  obtain ⟨j,hj⟩ := Option.isSome_iff_exists.mp e
  have z := transport E h
  rw [map_sub,map_pow,move] at z
  exact ⟨j,hj,recover_axis (at_origin E i) z (remaining_square A hj)⟩

end RankOne
end Polar
end HExt
end HigherReconstruction.Characteristic.K
