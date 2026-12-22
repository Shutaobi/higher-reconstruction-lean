import HigherReconstruction.D5GeoCech
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct

/-! Completion of a checked augmented Čech row means tensoring with the
completed base. No finiteness over B is imposed on affine cochain
terms. Only a separate finite-module comparison identifies the
completed global augmented term with its adic module completion.

In general these procedures differ on a cochain: for B = k[t]_(t) and
the chart B[1/t], base extension to the completion gives k((t)), while
the t-adic completion of the chart module vanishes. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open scoped TensorProduct
universe u v
variable {B : Type v} [CommRing B] [IsNoetherianRing B]

theorem actualAugmentedCech_complete_by_base_tensor
    (I : Ideal B)
    {Λ E : Type*} [AddCommGroup Λ] [AddCommGroup E] [Module B Λ] [Module B E]
    {M : ℕ → Type u} [∀ n, AddCommGroup (M n)] [∀ n, Module B (M n)]
    {i : Λ →ₗ[B] E} {d₀ : E →ₗ[B] M 0} {d : ∀ n, M n →ₗ[B] M (n+1)}
    (h : Augmented i d₀ d) :
    Augmented (M := fun n => AdicCompletion I B ⊗[B] M n)
      (i.lTensor (AdicCompletion I B)) (d₀.lTensor (AdicCompletion I B))
      (fun n => (d n).lTensor (AdicCompletion I B)) := by
  letI : Module.Flat B (AdicCompletion I B) := AdicCompletion.flat_of_isNoetherian I
  exact complete (AdicCompletion I B) h

def actualGlobalEnd_adicComparison_of_finite
    (I : Ideal B) (Λ : Type v) [AddCommGroup Λ] [Module B Λ] [Module.Finite B Λ] :
    AdicCompletion I B ⊗[B] Λ ≃ₗ[AdicCompletion I B] AdicCompletion I Λ :=
  AdicCompletion.ofTensorProductEquivOfFiniteNoetherian I Λ

theorem actualGlobalEnd_adicComparison_reads_original
    (I : Ideal B) {Λ : Type v} [AddCommGroup Λ] [Module B Λ] [Module.Finite B Λ] (z : Λ) :
    actualGlobalEnd_adicComparison_of_finite I Λ ((1 : AdicCompletion I B) ⊗ₜ[B] z) =
      AdicCompletion.of I Λ z := by
  rw [actualGlobalEnd_adicComparison_of_finite, AdicCompletion.ofTensorProductEquivOfFiniteNoetherian_apply,
    AdicCompletion.ofTensorProduct_tmul, one_smul]

#print axioms actualAugmentedCech_complete_by_base_tensor
#print axioms actualGlobalEnd_adicComparison_of_finite
#print axioms actualGlobalEnd_adicComparison_reads_original
end HigherReconstruction.D5ActualAffine
end
