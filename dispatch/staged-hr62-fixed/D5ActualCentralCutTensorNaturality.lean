import D5ActualCentralQuotientTensorModule

/-! Transport the already verified tensor Čech squares to the actual
principal time-quotient squares, retaining the 1⊗ read on every term. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time
open scoped TensorProduct
universe u
variable {R S M N M' N' : Type u} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N']

def actualCentralCutTermEquiv (p : FibreMap R S) (hp : algebraMap R S = p.q)
    (β : (S ⊗[R] M) ≃ₗ[R] M') : Mod p.t M ≃ₗ[R] M' :=
  (actualCutQuotientEquivTensor p hp).trans β

theorem actualCentralCutTermEquiv_reads (p : FibreMap R S) (hp : algebraMap R S = p.q)
    (β : (S ⊗[R] M) ≃ₗ[R] M') (x : M) :
    actualCentralCutTermEquiv p hp β (reduce p.t M x) = β ((1 : S) ⊗ₜ[R] x) :=
  congrArg β (actualCutQuotientEquivTensor_reads p hp x)

theorem actualCentralCutTermEquiv_comp (p : FibreMap R S) (hp : algebraMap R S = p.q)
    (β : (S ⊗[R] M) ≃ₗ[R] M') (β' : (S ⊗[R] N) ≃ₗ[R] N')
    (d : M →ₗ[R] N) (d' : M' →ₗ[R] N')
    (h : β'.toLinearMap.comp (d.lTensor S) = d'.comp β.toLinearMap) (x : Mod p.t M) :
    actualCentralCutTermEquiv p hp β' (cut p.t d x) = d' (actualCentralCutTermEquiv p hp β x) := by
  obtain ⟨a, rfl⟩ := onto p.t M x
  rw [cut_apply, actualCentralCutTermEquiv_reads, actualCentralCutTermEquiv_reads]
  simpa only [LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_coe] using
    LinearMap.congr_fun h ((1 : S) ⊗ₜ[R] a)

#print axioms actualCentralCutTermEquiv_reads
#print axioms actualCentralCutTermEquiv_comp
end HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time
end
