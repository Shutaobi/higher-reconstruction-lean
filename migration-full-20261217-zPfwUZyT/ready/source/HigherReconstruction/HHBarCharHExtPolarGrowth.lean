import HigherReconstruction.HHBarCharHExtPolarMotion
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

/-- If T is not largest even after changing coordinates and multiplying by
a unit, a transported omitted-coordinate vector field must have a nonzero
velocity outside T. Normalize that actual logarithmic derivation. -/
theorem gain (free : FormalCoordinateErasure.erase T F = F)
    (small : ¬Flow.Maximal T F) :
    ∃ i, i ∉ T ∧ ∃ D : FieldD k I, D (X i) = 1 ∧ ∃ a, D F = a*F := by
  by_contra hn
  apply small
  refine ⟨free,?_⟩
  intro E u g U hu c erased
  refine velocity_rank T U (motion E U) ?_ (motion_full E U)
  intro j i hi
  by_contra ne
  obtain ⟨a,ha⟩ := motion_log E hu c erased j
  obtain ⟨v,hv⟩ := MvPowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr ne)
  refine hn ⟨i,hi,(↑v⁻¹ : P k I) • motion E U j,?_,↑v⁻¹ * a,?_⟩
  · rw [Derivation.smul_apply,smul_eq_mul,← hv,Units.inv_mul]
  · rw [Derivation.smul_apply,smul_eq_mul,ha,mul_assoc]

/-- On the square of the maximal ideal, a derivation has zero constant term. -/
theorem D2 (D : FieldD k I) (hf : F ∈ IsLocalRing.maximalIdeal (P k I)^2) :
    constantCoeff (D F) = 0 := by
  rw [sq] at hf
  refine Submodule.mul_induction_on (C:=fun z => constantCoeff (D z) = 0) hf ?_ ?_
  · intro x hx y hy
    rw [D.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,maximal_zero hx,
      maximal_zero hy,zero_mul,zero_mul,zero_add]
  · intro x y hx hy
    rw [map_add,map_add,hx,hy,zero_add]

def commD (D E : FieldD k I) : FieldD k I :=
  Derivation.mk' (D.toLinearMap.comp E.toLinearMap - E.toLinearMap.comp D.toLinearMap)
    (fun x y => by
      change D (E (x*y)) - E (D (x*y)) = x * (D (E y)-E (D y)) + y * (D (E x)-E (D x))
      simp only [Derivation.leibniz,smul_eq_mul,map_add]
      ring)

theorem D_gradient (D E : FieldD k I) (hf : F ∈ IsLocalRing.maximalIdeal (P k I)^2)
    {a : P k I} (logF : D F = a*F) : constantCoeff (D (E F)) = 0 := by
  have t : constantCoeff (D (E F) - E (D F)) = 0 := D2 (commD D E) hf
  rw [map_sub,logF,D2 E (Ideal.mul_mem_left _ a hf),sub_zero] at t
  exact t

#print axioms gain
#print axioms D_gradient
end Polar
end HExt
end HigherReconstruction.Characteristic.K
