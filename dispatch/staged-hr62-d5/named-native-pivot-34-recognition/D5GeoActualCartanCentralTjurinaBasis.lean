import D5GeoActualCartanCentralTjurinaCoeffKernel
import D5GeoActualCartanCentralTjurinaSpan
import Mathlib.LinearAlgebra.StdBasis

/-! Independence and spanning are proved in the same central
Tjurina quotient; the literal ordered basis is (1,Y,Y²,Y³,Z). -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl.CentralTjurina
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem normalToQuotient_injective : Function.Injective (normalToQuotient K) := by
  intro u v h
  have hI : linearNormal K u - linearNormal K v ∈ jacobianIdeal K :=
    (Ideal.Quotient.eq (I := jacobianIdeal K)).mp h
  have hR := coefficients_mem_actualJacobianIdeal K hI
  rw [map_sub, coefficients_linearNormal, coefficients_linearNormal] at hR
  exact sub_eq_zero.mp hR

def actualD5CentralTjurinaEquiv : (Fin 5 → K) ≃ₗ[K] Ring K :=
  LinearEquiv.ofBijective (normalToQuotient K)
    ⟨normalToQuotient_injective K, normalToQuotient_surjective K⟩

theorem actualD5CentralTjurinaEquiv_apply (v : Fin 5 → K) :
    actualD5CentralTjurinaEquiv K v = mk K (linearNormal K v) := rfl

def actualD5CentralTjurinaBasis : Module.Basis (Fin 5) K (Ring K) :=
  (Pi.basisFun K (Fin 5)).map (actualD5CentralTjurinaEquiv K)

set_option linter.unusedSimpArgs false in
theorem actualD5CentralTjurinaBasis_reads (j : Fin 5) :
    actualD5CentralTjurinaBasis K j =
      ![1, mk K (Y K), mk K (Y K)^2, mk K (Y K)^3, mk K (Z K)] j := by
  simp only [actualD5CentralTjurinaBasis, Module.Basis.map_apply, Pi.basisFun_apply,
    actualD5CentralTjurinaEquiv_apply]
  fin_cases j <;> simp [linearNormal, Pi.single_apply]

#print axioms normalToQuotient_injective
#print axioms actualD5CentralTjurinaEquiv_apply
#print axioms actualD5CentralTjurinaBasis_reads
end HigherReconstruction.D5Contact.Formal.Geometry.Weyl.CentralTjurina
