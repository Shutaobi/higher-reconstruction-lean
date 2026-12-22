import HigherReconstruction.D5GeoCechAlg

/-! Identify the two actual global H⁰ algebras by their common image
in the target zero-slot algebra. This uses the actual augmented
injections and an intertwining of the two genuine first differentials;
it is not an isomorphism of unrelated rings of equal dimension. -/
noncomputable section

namespace HigherReconstruction.D5Contact.Formal.Geometry.Cech
open scoped TensorProduct
universe u

private def sameHZeroSubalgebraCongr {A P : Type u} [CommRing A] [Ring P] [Algebra A P]
    {S T : Subalgebra A P} (same : S = T) : S ≃ₐ[A] T := by
  subst T
  exact { RingEquiv.refl S with commutes' := fun _ => rfl }

private theorem sameHZeroSubalgebraCongr_val {A P : Type u} [CommRing A] [Ring P] [Algebra A P]
    {S T : Subalgebra A P} (same : S = T) (x : S) :
    (sameHZeroSubalgebraCongr same x : P) = (x : P) := by
  subst T
  rfl

variable {B A Λ Λ' E E' F F' : Type u} [CommRing B] [CommRing A]
variable [Ring Λ] [Ring Λ'] [Ring E] [Ring E']
variable [Algebra A Λ] [Algebra A Λ'] [Algebra A E] [Algebra A E']
variable [Module B E] [Module B E'] [AddCommGroup F] [Module B F] [AddCommGroup F'] [Module B F']

theorem actualHZeroAlgEquiv_of_exact_natural_slots
    (i : Λ →ₐ[A] E) (j : Λ' →ₐ[A] E') (d : E →ₗ[B] F) (d' : E' →ₗ[B] F')
    (β : E ≃ₐ[A] E') (γ : F ≃ₗ[B] F')
    (hi : Function.Injective i) (hj : Function.Injective j)
    (he : Function.Exact i d) (he' : Function.Exact j d')
    (square : ∀ x : E, γ (d x) = d' (β x)) :
    ∃ e : Λ ≃ₐ[A] Λ', ∀ x, j (e x) = β (i x) := by
  let k : Λ →ₐ[A] E' := β.toAlgHom.comp i
  have hk : Function.Injective k := β.injective.comp hi
  have same : k.range = j.range := by
    apply SetLike.ext
    intro z
    obtain ⟨x, rfl⟩ := β.surjective z
    constructor
    · rintro ⟨y, hy⟩
      have e : i y = x := β.injective hy
      have zero : d x = 0 := (he x).mpr ⟨y, e⟩
      have targetZero : d' (β x) = 0 := by rw [← square x, zero, map_zero]
      exact (he' (β x)).mp targetZero
    · intro mem
      have hz : d' (β x) = 0 := (he' (β x)).mpr mem
      have e : d x = 0 := γ.injective ((square x).trans (hz.trans (map_zero γ).symm))
      obtain ⟨y, hy⟩ := (he x).mp e
      exact ⟨y, congrArg β hy⟩
  let iRange := AlgEquiv.ofInjective k hk
  let jRange := AlgEquiv.ofInjective j hj
  let glued := iRange.trans ((sameHZeroSubalgebraCongr same).trans jRange.symm)
  refine ⟨glued, ?_⟩
  intro x
  change ((jRange (jRange.symm (sameHZeroSubalgebraCongr same (iRange x))) : j.range) : E') =
    ((iRange x : k.range) : E')
  rw [jRange.apply_symm_apply]
  exact sameHZeroSubalgebraCongr_val same (iRange x)

section Basetensor
variable {K L P Q : Type u} [Ring K] [Ring L] [Ring P] [Ring Q]
variable [Algebra B K] [Algebra B P] [Algebra B A] [Algebra A L] [Algebra A Q] [Module B Q]
variable {M : ℕ → Type u} [∀ n, AddCommGroup (M n)] [∀ n, Module B (M n)]

theorem actualHZeroAlgEquiv_of_first_tensor
    {i : K →ₐ[B] P} {d₀ : P →ₗ[B] M 0} {d : ∀ n, M n →ₗ[B] M (n+1)}
    (augmented : Augmented i.toLinearMap d₀ d)
    (bound : Bounded M) (terms : ∀ n, Module.Flat B (M n))
    (j : L →ₐ[A] Q) (d' : Q →ₗ[B] F')
    (β : (A ⊗[B] P) ≃ₐ[A] Q) (γ : (A ⊗[B] M 0) ≃ₗ[B] F')
    (hj : Function.Injective j) (he' : Function.Exact j d')
    (square : ∀ x, γ (d₀.lTensor A x) = d' (β x)) :
    ∃ e : (A ⊗[B] K) ≃ₐ[A] L, ∀ x, j (e x) = β (base A i x) := by
  have h := pull A augmented bound terms
  exact actualHZeroAlgEquiv_of_exact_natural_slots (base A i) j (d₀.lTensor A) d' β γ h.inject hj h.zero he' square

theorem actualHZeroAlgEquiv_of_flat_completion [Module.Flat B A]
    {i : K →ₐ[B] P} {d₀ : P →ₗ[B] M 0} {d : ∀ n, M n →ₗ[B] M (n+1)}
    (augmented : Augmented i.toLinearMap d₀ d)
    (j : L →ₐ[A] Q) (d' : Q →ₗ[B] F')
    (β : (A ⊗[B] P) ≃ₐ[A] Q) (γ : (A ⊗[B] M 0) ≃ₗ[B] F')
    (hj : Function.Injective j) (he' : Function.Exact j d')
    (square : ∀ x, γ (d₀.lTensor A x) = d' (β x)) :
    ∃ e : (A ⊗[B] K) ≃ₐ[A] L, ∀ x, j (e x) = β (base A i x) := by
  have h := complete A augmented
  exact actualHZeroAlgEquiv_of_exact_natural_slots (base A i) j (d₀.lTensor A) d' β γ h.inject hj h.zero he' square

end Basetensor

#print axioms actualHZeroAlgEquiv_of_exact_natural_slots
#print axioms actualHZeroAlgEquiv_of_first_tensor
#print axioms actualHZeroAlgEquiv_of_flat_completion
end HigherReconstruction.D5Contact.Formal.Geometry.Cech
end
