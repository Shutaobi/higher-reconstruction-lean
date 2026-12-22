import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! The usual residue tensor reads the same scalar quotient.
Only the surjection on modules and its exact pure-tensor read
are needed for Nakayama; no extra tensor-quotient library is used. -/
open scoped TensorProduct
noncomputable section
namespace HigherReconstruction.HROriginalKMResidueTensorQuotientRead
universe u v w
variable {R : Type u} [CommRing R] {S : Type v} [CommRing S] [Algebra R S]
variable (M : Type w) [AddCommGroup M] [Module R M]

private def quotientScalarBilin (I : Ideal R) :
    (R ⧸ I) →ₗ[R] M →ₗ[R] M ⧸ (I • (⊤ : Submodule R M)) :=
  (I : Submodule R R).liftQ
    ((LinearMap.lsmul R M).compr₂ (I • (⊤ : Submodule R M)).mkQ) (by
      intro r hr
      apply LinearMap.mem_ker.mpr
      apply LinearMap.ext
      intro x
      change (Submodule.Quotient.mk (r • x) : M ⧸ (I • (⊤ : Submodule R M))) = 0
      exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.smul_mem_smul hr (by trivial)))

private theorem quotientScalarBilin_read (I : Ideal R) (r : R) (x : M) :
    quotientScalarBilin M I (Ideal.Quotient.mk I r) x = Submodule.Quotient.mk (r • x) :=
  rfl

private def surjectiveScalarQuotient (hs : Function.Surjective (algebraMap R S)) :
    (R ⧸ RingHom.ker (algebraMap R S)) ≃ₐ[R] S :=
  Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId R S) hs

def residueTensorQuotientRead (hs : Function.Surjective (algebraMap R S)) :
    S ⊗[R] M →ₗ[R] M ⧸ (RingHom.ker (algebraMap R S) • (⊤ : Submodule R M)) :=
  TensorProduct.lift ((quotientScalarBilin M (RingHom.ker (algebraMap R S))).comp
    (surjectiveScalarQuotient hs).symm.toLinearEquiv.toLinearMap)

theorem residueTensorQuotientRead_tmul (hs : Function.Surjective (algebraMap R S)) (a : R) (x : M) :
    residueTensorQuotientRead M hs (algebraMap R S a ⊗ₜ[R] x) = Submodule.Quotient.mk (a • x) := by
  let e := surjectiveScalarQuotient hs
  have he : e (Ideal.Quotient.mk (RingHom.ker (algebraMap R S)) a) = algebraMap R S a := e.commutes a
  have h : e.symm (algebraMap R S a) = Ideal.Quotient.mk (RingHom.ker (algebraMap R S)) a :=
    e.symm_apply_eq.mpr he.symm
  unfold residueTensorQuotientRead
  rw [TensorProduct.lift.tmul]
  change quotientScalarBilin M (RingHom.ker (algebraMap R S)) (e.symm (algebraMap R S a)) x = _
  rw [h,quotientScalarBilin_read]

theorem residueTensorQuotientRead_one_tmul (hs : Function.Surjective (algebraMap R S)) (x : M) :
    residueTensorQuotientRead M hs ((1 : S) ⊗ₜ[R] x) = Submodule.Quotient.mk x := by
  simpa only [map_one,one_smul] using residueTensorQuotientRead_tmul M hs (1 : R) x

theorem subsingleton_residueQuotient_of_tensor (hs : Function.Surjective (algebraMap R S))
    (h : Subsingleton (S ⊗[R] M)) :
    Subsingleton (M ⧸ (RingHom.ker (algebraMap R S) • (⊤ : Submodule R M))) := by
  apply (Submodule.Quotient.subsingleton_iff _).mpr
  intro x
  apply (Submodule.Quotient.mk_eq_zero _).mp
  have e : (1 : S) ⊗ₜ[R] x = 0 := h.elim _ _
  rw [← residueTensorQuotientRead_one_tmul M hs,e,map_zero]

#print axioms residueTensorQuotientRead_tmul
#print axioms residueTensorQuotientRead_one_tmul
#print axioms subsingleton_residueQuotient_of_tensor
end HigherReconstruction.HROriginalKMResidueTensorQuotientRead
