import HigherReconstruction.FAClosed
import HigherReconstruction.D5GeoGeometric

/-!
# Nonzero stable quotient and finiteness of the literal completed deletion
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

open scoped TensorProduct

universe u
variable {K : Type u} [Field K] {c : K}


open FiniteQuotient FiniteQuotient.Recognition.Periodic Cech BalancedModel
variable {T M : Type u} [CommRing T] [IsLocalRing T]
    [AddCommGroup M] [Module T M]

theorem nonzero_stable [Module.Finite T M] (h : ¬Module.Free T M) : Nontrivial (Stable T M) := by
  apply Ideal.Quotient.nontrivial
  intro he
  have one : (1 : Module.End T M) ∈ freeIdeal T M := by rw [he];trivial
  obtain ⟨F,_,_,_,_,i,r,hr⟩ := (through_iff _).mp one
  letI := Module.Projective.of_split i r (LinearMap.ext hr)
  exact h free_projective

section
variable {S P : Type u} [CommRing S] [CommRing P] [Algebra S P]
    {Λ E B : Type u} [Ring Λ] [Ring E] [Ring B] [Algebra S Λ] [Algebra S E] [Algebra S B]
    {G : ℕ → Type u} [∀ n, AddCommGroup (G n)] [∀ n, Module S (G n)]
    {i : Λ →ₐ[S] E} {d₀ : E →ₗ[S] G 0} {d : ∀ n, G n →ₗ[S] G (n+1)}
    {q : Λ →ₐ[S] B} {e : P ⊗[S] Λ}

theorem finite_deletion [Module.Finite P (base P i).range] (ac : Completed P i d₀ d)
    (del : QuotientBy (base P q) e) : Module.Finite P (P ⊗[S] B) := by
  obtain ⟨f,_⟩ := ac.2.2
  letI := Module.Finite.of_surjective f.symm.toLinearMap f.symm.surjective
  exact Module.Finite.of_surjective (base P q).toLinearMap del.onto

end
#print axioms finite_deletion
#print axioms nonzero_stable
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

