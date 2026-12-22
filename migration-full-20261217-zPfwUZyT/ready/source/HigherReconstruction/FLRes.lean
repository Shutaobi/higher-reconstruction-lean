import HigherReconstruction.FKSupport
import HigherReconstruction.D5GeoSerre

/-!
# Punctured local rings inherit the ambient finite resolution bound
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Height
open IsLocalRing FiniteQuotient FiniteQuotient.Recognition
open FiniteQuotient.Recognition.Periodic FiniteQuotient.Recognition.Periodic.Depth
open scoped Classical
universe u
variable {S R M : Type u} [CommRing S] [CommRing R] [AddCommGroup M] [Module S M]



namespace Prime
attribute [local instance] localized_finite
variable (p : Ideal S) [p.IsPrime] [IsLocalRing (loc p)] [IsNoetherianRing S]

theorem local_bound [Module.Finite S M] {n : ℕ} (b : Bound S n M) :
    Bound (loc p) n (LocalizedModule p.primeCompl M) := by
  letI := noeth p.primeCompl
  induction n generalizing M with
  | zero =>
    rw [Bound] at b ⊢
    letI := b
    exact free_loc _
  | succ n ih =>
    obtain ⟨k,f,hf⟩ := Module.Finite.exists_fin' S M
    letI := free_loc (F:=Fin k → S) p.primeCompl
    exact bound_splice (specialize p.primeCompl (cover f hf)) (ih (bound_step b (cover f hf)))

theorem local_residue [IsLocalRing S] {n : ℕ} (h : Parameters S n) :
    Bound (loc p) n ((loc p) ⧸ maximalIdeal (loc p)) := by
  obtain ⟨l,rfl,hg,hr⟩ := h
  exact bound_congr (residueEquiv p) _ (local_bound p (dimension l hg hr))

#print axioms local_bound
#print axioms local_residue
end Prime
end HigherReconstruction.D5Contact.Formal.Geometry.Height

