import HigherReconstruction.HHBarCharHExtPolarField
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

/-- The bilinear second jet of a cubic vanishes. No symmetry or
coordinate-vector hypothesis is required for the two derivations. -/
theorem cubic_jet (D E : FieldD k I)
    (hf : F ∈ IsLocalRing.maximalIdeal (P k I)^3) :
    constantCoeff (D (E F)) = 0 := by
  rw [pow_succ] at hf
  refine Submodule.mul_induction_on (C:=fun z => constantCoeff (D (E z)) = 0) hf ?_ ?_
  · intro x hx y hy
    have zx : x ∈ IsLocalRing.maximalIdeal (P k I) := by
      simpa only [pow_one] using
        Ideal.pow_le_pow_right (I:=IsLocalRing.maximalIdeal (P k I)) (by decide : 1≤2) hx
    simp only [Derivation.leibniz,smul_eq_mul,map_add,map_mul,maximal_zero zx,
      maximal_zero hy,D2 D hx,D2 E hx,zero_mul,mul_zero,zero_add]
  · intro x y hx hy
    rw [map_add,map_add,map_add,hx,hy,zero_add]

theorem square_jet (D E : FieldD k I) {t : P k I}
    (ht : constantCoeff t = 0)
    (hf : F - t^2 ∈ IsLocalRing.maximalIdeal (P k I)^3) :
    constantCoeff (D (E F)) = 2 * constantCoeff (D t) * constantCoeff (E t) := by
  have h := cubic_jet D E hf
  rw [map_sub,map_sub,map_sub,sub_eq_zero] at h
  rw [h,sq]
  simp only [Derivation.leibniz,smul_eq_mul,map_add,map_mul,ht,zero_mul]
  ring

theorem noncubic [CharZero k] {i : I}
    (h : F - (X i)^2 ∈ IsLocalRing.maximalIdeal (P k I)^3) :
    F ∉ IsLocalRing.maximalIdeal (P k I)^3 := by
  intro t
  have e := square_jet (coordDeriv i) (coordDeriv i) (constantCoeff_X i) h
  rw [cubic_jet _ _ t,coord_X,if_pos rfl,map_one,mul_one,mul_one] at e
  exact two_ne_zero e.symm

omit [Fintype I] [DecidableEq I] in
theorem at_origin (E : P k I ≃ₐ[k] P k I) (i : I) :
    constantCoeff (E (X i)) = 0 := by
  by_contra ne
  have u := (MvPowerSeries.isUnit_iff_constantCoeff).mpr (isUnit_iff_ne_zero.mpr ne)
  have v := u.map E.symm
  rw [AlgEquiv.symm_apply_apply] at v
  have z := MvPowerSeries.isUnit_iff_constantCoeff.mp v
  rw [constantCoeff_X] at z
  exact not_isUnit_zero z

theorem transport (E : P k I ≃ₐ[k] P k I)
    (h : F ∈ IsLocalRing.maximalIdeal (P k I)^3) :
    E F ∈ IsLocalRing.maximalIdeal (P k I)^3 :=
  map_order E.toAlgHom.toRingHom (at_origin E) h

end RankOne
end Polar
end HExt
end HigherReconstruction.Characteristic.K
