import HigherReconstruction.HHBarCharHExtPolarInput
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

open FormalCoordinateErasure
variable {U : Finset I}
abbrev FieldD (k : Type*) [Field k] (I : Type*) :=
  Derivation k (P k I) (P k I)

/-- Evaluate vectors along the surviving coordinate directions on a cotangent
vector. Each row is the velocity of one pulled-back coordinate derivative. -/
def tangent (T U : Finset I) (D : U → FieldD k I) :
    (T → k) →ₗ[k] (U → k) where
  toFun x j := ∑ i : T, x i * constantCoeff (D j (X i.val))
  map_add' x y := by
    ext j
    simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' c x := by
    ext j
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

theorem tangent_value (T : Finset I) (D : U → FieldD k I)
    (supported : ∀ j, ∀ i ∉ T, constantCoeff (D j (X i)) = 0)
    (hb : Splits F b) (j : U) :
    constantCoeff (D j F) = tangent T U D (fun i => constantCoeff (b i.val)) j := by
  rw [← hb,map_sum,map_sum]
  have e : (∑ i : {i : I // ¬ i ∈ T}, constantCoeff (D j (X i.val * b i.val))) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,constantCoeff_X,
        supported j _ i.property,zero_mul,mul_zero,add_zero]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => i ∈ T)
    (fun i => constantCoeff (D j (X i * b i))),e,add_zero]
  change _ = ∑ i : T, constantCoeff (b i.val) * constantCoeff (D j (X i.val))
  refine Finset.sum_congr (by ext; simp) ?_
  intro i _
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,constantCoeff_X,
        zero_mul,zero_add]

theorem velocity_rank (T U : Finset I) (D : U → FieldD k I)
    (supported : ∀ j, ∀ i ∉ T, constantCoeff (D j (X i)) = 0)
    (full : ∀ x : U → k, ∃ f : P k I, ∀ j, constantCoeff (D j f) = x j) :
    U.card ≤ T.card := by
  have surj : Function.Surjective (tangent T U D) := by
    intro x
    obtain ⟨f,hf⟩ := full x
    obtain ⟨a,e⟩ := exists_splitting (f - C (constantCoeff f))
      (by rw [map_sub,constantCoeff_C,sub_self])
    refine ⟨fun i => constantCoeff (a i.val),funext fun j => ?_⟩
    rw [← tangent_value T D supported e j,map_sub,c_eq_algebraMap,
      Derivation.map_algebraMap,sub_zero,hf]
  have r := (tangent T U D).finrank_range_le
  rw [LinearMap.range_eq_top.mpr surj,finrank_top,Module.finrank_pi,
    Module.finrank_pi,Fintype.card_coe,Fintype.card_coe] at r
  exact r

#print axioms velocity_rank
end Polar
end HExt
end HigherReconstruction.Characteristic.K
