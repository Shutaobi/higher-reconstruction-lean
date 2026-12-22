import HigherReconstruction.HBTotal
import HigherReconstruction.HBMarkers
import HigherReconstruction.HCDescend

/-!
# Coordinate comparison on the central ring with pointwise label identities
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time
universe u
variable {R Γ P Q M : Type u} [CommRing R] [Ring Γ] [Algebra R Γ]
  [Ring P] [Algebra R P] [AddCommGroup Q] [Module R Q] [AddCommGroup M] [Module R M]
set_option maxHeartbeats 1300000

open FiniteQuotient FiniteQuotient.Standard
namespace Atlas
variable (D : Atlas R Γ M)



variable {S T : Type u} [CommRing S] [AddCommGroup T] [Module S T]
    (f : FibreMap R S)

abbrev pieceScalars (i : Γ →ₐ[R] P) (d₀ : P →ₗ[R] Q) (j : Tag) :
    Module S (D.Piece f.t i d₀ j) :=
  f.scalars (X:=D.Piece f.t i d₀ j) (fun x => column_time x)

variable {N : ℕ → Type u} [∀ n, AddCommGroup (N n)] [∀ n, Module R (N n)]
    {i : Γ →ₐ[R] P} {d₀ : P →ₗ[R] N 0} {d : ∀ n, N n →ₗ[R] N (n+1)}
    (s : Central f.t i.toLinearMap d₀ d)
    (q : M →ₛₗ[f.q] T) (onto : Function.Surjective q)
    (ker : ∀ x, q x=0 ↔ ∃ y, f.t • y=x)

include s onto ker in
theorem coordinates :
    letI : ∀ j, Module S (D.Piece f.t i d₀ j) := D.pieceScalars f i d₀
    ∃ e : T ≃ₗ[S] D.Family f.t i d₀,
      (∀ x, e (q x) = D.restrict f.t s.original.zero x) ∧
      ∀ x j k, e (q (D.mark j x)) k = if k=j then e (q x) k else 0 := by
  letI : ∀ j, Module S (D.Piece f.t i d₀ j) := D.pieceScalars f i d₀
  have compat (r : R) (y : D.Family f.t i d₀) : f.q r • y = r • y :=
    funext fun j => f.smul (X:=D.Piece f.t i d₀ j) (fun x => column_time x) r (y j)
  obtain ⟨e,he⟩ := f.compare q (D.restrict f.t s.original.zero) onto (D.restrict_onto s)
    (fun x => (ker x).trans (D.restrict_zero s.original.zero (s.regular 0) s.original.inject x).symm) compat
  exact ⟨e,he,fun x j k => by rw [he,he,D.labelled]⟩

#print axioms coordinates

end Atlas
end HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time

