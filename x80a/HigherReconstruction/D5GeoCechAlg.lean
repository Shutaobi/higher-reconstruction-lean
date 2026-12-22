import HigherReconstruction.D5GeoCech
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Keeping endomorphism multiplication in the Čech comparison

The zero cycles form the actual image subalgebra in degree-zero
cochains, and the isomorphism is the tautological map on cochains.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Cech
open scoped TensorProduct
open CompletedBarFlatComplex
variable {B : Type*} [CommRing B]


universe u
variable {Λ E : Type*} [Ring Λ] [Ring E] [Algebra B Λ] [Algebra B E]
  {M : ℕ → Type u} [∀ n, AddCommGroup (M n)] [∀ n, Module B (M n)]
  {i : Λ →ₐ[B] E} {d₀ : E →ₗ[B] M 0} {d : ∀ n, M n →ₗ[B] M (n+1)}

variable (A : Type*) [CommRing A] [Algebra B A]

def base (f : Λ →ₐ[B] E) : A ⊗[B] Λ →ₐ[A] A ⊗[B] E :=
  Algebra.TensorProduct.map (AlgHom.id A A) f

theorem base_apply (f : Λ →ₐ[B] E) (x : A ⊗[B] Λ) :
    base A f x = f.toLinearMap.lTensor A x := rfl

theorem base_tmul (f : Λ →ₐ[B] E) (a : A) (x : Λ) :
    base A f (a ⊗ₜ[B] x) = a ⊗ₜ[B] f x := by
  rw [base,Algebra.TensorProduct.map_tmul];rfl

theorem algebra (h : Augmented i.toLinearMap d₀ d) :
    (∀ z, z ∈ i.range ↔ d₀ z = 0) ∧
    ∃ e : Λ ≃ₐ[B] i.range, ∀ x, (e x : E) = i x :=
  ⟨fun z => (h.zero z).symm,AlgEquiv.ofInjective i h.inject,fun _ => rfl⟩

theorem changed
    (h : Augmented (M:=fun n => A ⊗[B] M n) (i.toLinearMap.lTensor A)
      (d₀.lTensor A) (fun n => (d n).lTensor A)) :
    (∀ z, z ∈ (base A i).range ↔ d₀.lTensor A z = 0) ∧
    ∃ e : (A ⊗[B] Λ) ≃ₐ[A] (base A i).range, ∀ x, (e x : A ⊗[B] E) = base A i x :=
  ⟨fun z => (h.zero z).symm,AlgEquiv.ofInjective _ h.inject,fun _ => rfl⟩

theorem first_algebra (h : Augmented i.toLinearMap d₀ d)
    (bound : Bounded M) (terms : ∀ n, Module.Flat B (M n)) :
    (∀ z, z ∈ (base A i).range ↔ d₀.lTensor A z = 0) ∧
    ∃ e : (A ⊗[B] Λ) ≃ₐ[A] (base A i).range, ∀ x, (e x : A ⊗[B] E) = base A i x :=
  changed A (pull A h bound terms)

theorem completed_algebra [Module.Flat B A] (h : Augmented i.toLinearMap d₀ d) :
    (∀ z, z ∈ (base A i).range ↔ d₀.lTensor A z = 0) ∧
    ∃ e : (A ⊗[B] Λ) ≃ₐ[A] (base A i).range, ∀ x, (e x : A ⊗[B] E) = base A i x :=
  changed A (complete A h)


end Cech

end HigherReconstruction.D5Contact.Formal.Geometry
