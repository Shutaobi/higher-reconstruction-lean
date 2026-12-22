import HigherReconstruction.D5GeoRankHessian
import HigherReconstruction.HHBarCharHExtPolarFinite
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
variable [Fintype I] [DecidableEq I] [Fintype J]
    (A : Split k I J)

/-- A nonzero hyperbolic pair gives a two-by-two Hessian minor
with a zero diagonal entry and a nonzero off-diagonal entry. This
cannot be the Hessian of a single square modulo cubics. -/
theorem no_pair [CharZero k] {t : P k I} (ht : constantCoeff t = 0)
    (h : A.potential - t^2 ∈ IsLocalRing.maximalIdeal (P k I)^3) : IsEmpty J := by
  constructor
  intro j
  let D := coordDeriv (R:=k) (A.y j)
  let E := coordDeriv (R:=k) (A.w j)
  have e : D A.potential = X (A.w j) := A.coord.left_D A.h j
  have v := square_jet D D ht h
  rw [e] at v
  have z : D (X (A.w j)) = 0 := by
    simp [D,coord_X,A.coord.apart j j]
  rw [z,map_zero] at v
  have zero : constantCoeff (D t) = 0 := by
    rcases mul_eq_zero.mp v.symm with s | s
    · exact (mul_eq_zero.mp s).resolve_left two_ne_zero
    · exact s
  have r := square_jet E D ht h
  have a : E (X (A.w j)) = 1 := by simp [E,coord_X]
  rw [e,a,map_one,zero,mul_zero] at r
  exact one_ne_zero r

theorem remaining [IsEmpty J] (o : A.o = none) :
    A.potential ∈ IsLocalRing.maximalIdeal (P k I)^3 := by
  have qo : quadratic k A.o = 0 := by rw [o,quadratic]
  rw [Split.potential,splitF,Finset.sum_of_isEmpty,zero_add,qo,zero_add]
  refine map_order (inlineP k _).toRingHom ?_ A.order
  intro i
  change constantCoeff (inlineP k _ (X i)) = 0
  rw [inlineP,substAlgHom_X,variablesIn,constantCoeff_X]

theorem shape [CharZero k] {i : I}
    (h : F - (X i)^2 ∈ IsLocalRing.maximalIdeal (P k I)^3)
    (E : P k I ≃ₐ[k] P k I) (move : E F = A.potential) :
    IsEmpty J ∧ A.o.isSome = true := by
  have v := transport E h
  rw [map_sub,map_pow,move] at v
  haveI em : IsEmpty J := no_pair A (at_origin E i) v
  refine ⟨em,?_⟩
  cases ho : A.o with
  | some j => rfl
  | none =>
    have a := remaining A ho
    rw [←move] at a
    have b := transport E.symm a
    rw [AlgEquiv.symm_apply_apply] at b
    exact (noncubic h b).elim

theorem count [IsEmpty J] (o : A.o.isSome = true) :
    Fintype.card A.residual = Fintype.card I - 1 := by
  obtain ⟨i,hi⟩ : ∃ i, A.o = some i := Option.isSome_iff_exists.mp o
  have one : axes A.y A.w A.o = {i} := by
    ext a
    rw [mem_axes]
    simp [hi]
  change Fintype.card {a : I // a ∉ axes A.y A.w A.o} = _
  rw [Fintype.card_subtype_compl (fun a => a ∈ axes A.y A.w A.o),one]
  simp

end RankOne
end Polar
end HExt
end HigherReconstruction.Characteristic.K
