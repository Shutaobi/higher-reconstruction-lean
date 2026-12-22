import HigherReconstruction.HHBarCharHExtPolarTangent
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

variable {U : Finset I}

section Pull
variable {J₀ : Type*} (a : P k I →ₐ[k] P k J₀) (p : P k J₀ →ₐ[k] P k I)
    (e : ∀ x, p (a x) = x) (D : FieldD k J₀)

/-- Both change of coordinates and restriction of a field to the residual slice. -/
def pullD (e : ∀ x, p (a x) = x) (D : FieldD k J₀) : FieldD k I :=
  Derivation.mk'
    { toFun := fun x => p (D (a x))
      map_add' := fun x y => by rw [map_add,map_add,map_add]
      map_smul' := fun c x => by rw [map_smul,D.map_smul,map_smul,RingHom.id_apply] }
    (fun x y => by
      change p (D (a (x*y))) = x * p (D (a y)) + y * p (D (a x))
      rw [map_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,e,e])

theorem pull_apply (x : P k I) : pullD a p e D x = p (D (a x)) := rfl
end Pull

variable (E : P k I ≃ₐ[k] P k I)

def motion (U : Finset I) (j : U) : FieldD k I :=
  pullD E.toAlgHom E.symm.toAlgHom (fun x => E.symm_apply_apply x) (coordDeriv j.val)

theorem motion_apply (j : U) (x : P k I) :
    motion E U j x = E.symm (coordDeriv (R:=k) j.val (E x)) := rfl

theorem motion_full (U : Finset I) (x : U → k) :
    ∃ f : P k I, ∀ j, constantCoeff (motion E U j f) = x j := by
  refine ⟨E.symm (∑ t : U, C (x t) * X t.val),?_⟩
  intro j
  rw [motion_apply,E.apply_symm_apply,map_sum,Finset.sum_eq_single j]
  · rw [Derivation.leibniz,c_eq_algebraMap,Derivation.map_algebraMap,smul_zero,add_zero,
       coord_X,if_pos rfl,smul_eq_mul,mul_one,E.symm.commutes,← c_eq_algebraMap,constantCoeff_C]
  · intro t _ ne
    have d : j.val ≠ t.val := fun e => ne (Subtype.ext e.symm)
    rw [Derivation.leibniz,c_eq_algebraMap,Derivation.map_algebraMap,smul_zero,
        coord_X,if_neg d,smul_zero,add_zero]
  · simp

theorem motion_log {u g : P k I} (hu : IsUnit u) (contact : E F = u*g)
    (free : FormalCoordinateErasure.erase U g = g) (j : U) :
    ∃ a, motion E U j F = a*F := by
  obtain ⟨v,rfl⟩ := hu
  refine ⟨E.symm (coordDeriv (R:=k) j.val (v:P k I) * ↑v⁻¹),?_⟩
  apply E.injective
  rw [motion_apply,map_mul,E.apply_symm_apply,E.apply_symm_apply,contact,Derivation.leibniz,
    free_derivative free j.property,smul_zero,zero_add,smul_eq_mul,
    mul_assoc,←mul_assoc (↑v⁻¹ : P k I),Units.inv_mul,one_mul,mul_comm]

#print axioms motion_log
#print axioms motion_full
end Polar
end HExt
end HigherReconstruction.Characteristic.K
