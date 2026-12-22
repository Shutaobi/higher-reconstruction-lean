import HigherReconstruction.D5GeoCech

/-!
# The positive terms of a finite ordered affine cover

Choose one increasing intersection per nonempty subset of the ordered cover.
The positive degree n+1 uses subsets of cardinal n+2. We use actual finite
products of the intersection section modules (which may vary by subset).
This file does not replace the cited augmented exactness of the Čech differential.
-/
namespace HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u
variable (B : Type u) [CommRing B] (cover : ℕ)

abbrev Intersection (degree : ℕ) := {s : Finset (Fin cover) // s.card = degree+1}

variable (Sections : Finset (Fin cover) → Type u)
  [∀ j, AddCommGroup (Sections j)] [∀ j, Module B (Sections j)]

abbrev Positive (n : ℕ) := ∀ s : Intersection cover (n+1), Sections s.val

omit [∀ j, AddCommGroup (Sections j)] in
theorem positive_bounded : Bounded (Positive cover Sections) := by
  refine ⟨cover, fun n hn => ⟨fun f g => ?_⟩⟩
  funext s
  have h := Finset.card_le_univ s.val
  have h' := s.property
  rw [Fintype.card_fin] at h
  omega

theorem positive_flat (flat : ∀ s : Finset (Fin cover), s.Nonempty → Module.Flat B (Sections s))
    (n : ℕ) : Module.Flat B (Positive cover Sections n) := by
  classical
  letI : ∀ s : Intersection cover (n+1), Module.Flat B (Sections s.val) :=
    fun s => flat _ (Finset.card_pos.mp (by rw [s.property]; omega))
  let e : (Π₀ s : Intersection cover (n+1), Sections s.val) ≃ₗ[B] Positive cover Sections n :=
    DFinsupp.linearEquivFunOnFintype
  exact Module.Flat.of_linearEquiv e.symm

theorem positive_flat_affine
    (Functions : Finset (Fin cover) → Type u)
    [∀ j, AddCommGroup (Functions j)] [∀ j, Module B (Functions j)]
    (flat : ∀ s : Finset (Fin cover), s.Nonempty → Module.Flat B (Functions s))
    (rank : Finset (Fin cover) → ℕ)
    (frame : ∀ s : Finset (Fin cover), s.Nonempty →
      Sections s ≃ₗ[B] (Fin (rank s) → Functions s)) (n : ℕ) :
    Module.Flat B (Positive cover Sections n) := by
  apply positive_flat B cover Sections (n := n)
  intro s hs
  classical
  letI : Module.Flat B (Functions s) := flat s hs
  let e : (Π₀ _ : Fin (rank s), Functions s) ≃ₗ[B] (Fin (rank s) → Functions s) :=
    DFinsupp.linearEquivFunOnFintype
  exact Module.Flat.of_linearEquiv ((frame s hs).trans e.symm)

#print axioms positive_flat_affine

open scoped TensorProduct

theorem positive_pull (W : Type u) [AddCommGroup W] [Module B W]
    {Λ E : Type u} [AddCommGroup Λ] [Module B Λ] [AddCommGroup E] [Module B E]
    (i : Λ →ₗ[B] E) (d₀ : E →ₗ[B] Positive cover Sections 0)
    (d : ∀ n, Positive cover Sections n →ₗ[B] Positive cover Sections (n+1))
    (h : Augmented i d₀ d)
    (flat : ∀ s : Finset (Fin cover), s.Nonempty → Module.Flat B (Sections s)) :
    Augmented (i.lTensor W) (d₀.lTensor W) (fun n => (d n).lTensor W) :=
  pull W h (positive_bounded cover Sections) (positive_flat B cover Sections flat)

#print axioms positive_pull
#print axioms positive_bounded
#print axioms positive_flat
end HigherReconstruction.D5Contact.Formal.Geometry.Cech
