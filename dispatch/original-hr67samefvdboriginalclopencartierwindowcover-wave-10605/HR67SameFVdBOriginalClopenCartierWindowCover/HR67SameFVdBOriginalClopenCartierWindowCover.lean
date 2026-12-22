import HigherReconstruction.HR67SameFOriginalOrdinaryFibreClosedSupport

/-! The clopen piece lifted from the ordinary fibre of one fixed
schematic closure is unique as a support. The accompanying
two-open cover is the actual restriction of the original window
after removing the other piece, together with the complement of the
chosen piece. These statements do not construct a scheme closure or
identify schemes from equal point sets. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u

variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}} [IsLocalRing R]
  (f : X ⟶ Spec R)

theorem nativeSameFOriginalClosedFibre_clopen_support_unique
    (hclosed : IsClosedMap f.base) (S : Set X) {D₁ D₂ E₁ E₂ : Set X}
    (hD₁ : IsClosed D₁) (hD₂ : IsClosed D₂) (hE₁ : IsClosed E₁) (hE₂ : IsClosed E₂)
    (h₁ : D₁ ∪ E₁ = S) (h₂ : D₂ ∪ E₂ = S)
    (hd₁ : Disjoint D₁ E₁) (hd₂ : Disjoint D₂ E₂)
    (hF : ∀ y : nativeSameFOriginalClosedFibre f,
      (nativeSameFOriginalClosedFibre_toX f).base y ∈ D₁ ↔
      (nativeSameFOriginalClosedFibre_toX f).base y ∈ D₂) :
    D₁ = D₂ := by
  have separates {P Q : Set X} (hP : IsClosed P) (hQ : IsClosed Q)
      (h : ∀ y : nativeSameFOriginalClosedFibre f,
        (nativeSameFOriginalClosedFibre_toX f).base y ∈ P →
        (nativeSameFOriginalClosedFibre_toX f).base y ∉ Q) : Disjoint P Q := by
    apply Set.disjoint_left.mpr
    intro x hxP hxQ
    obtain ⟨y, hy⟩ := nativeSameFOriginalClosedFibre_meets_nonempty_closed f hclosed
      (hP.inter hQ) ⟨x, hxP, hxQ⟩
    exact h y hy.1 hy.2
  have h₁₂ : Disjoint D₁ E₂ := separates hD₁ hE₂ fun y hy hE =>
    Set.disjoint_left.mp hd₂ ((hF y).mp hy) hE
  have h₂₁ : Disjoint D₂ E₁ := separates hD₂ hE₁ fun y hy hE =>
    Set.disjoint_left.mp hd₁ ((hF y).mpr hy) hE
  ext x
  constructor
  · intro hx
    have hU : x ∈ D₂ ∪ E₂ := by
      rw [h₂, ← h₁]
      exact Or.inl hx
    exact hU.elim id (fun hy => (Set.disjoint_left.mp h₁₂ hx hy).elim)
  · intro hx
    have hU : x ∈ D₁ ∪ E₁ := by
      rw [h₁, ← h₂]
      exact Or.inl hx
    exact hU.elim id (fun hy => (Set.disjoint_left.mp h₂₁ hx hy).elim)

theorem nativeSameFOriginalClosedFibre_clopen_cartier_window_cover
    (hclosed : IsClosedMap f.base) (D E : Set X) (hD : IsClosed D) (hE : IsClosed E)
    (hd : Disjoint D E) (W : X.Opens)
    (hW : ∀ y : nativeSameFOriginalClosedFibre f,
      (nativeSameFOriginalClosedFibre_toX f).base y ∈ D →
      (nativeSameFOriginalClosedFibre_toX f).base y ∈ W) :
    let A : X.Opens := ⟨(W : Set X) ∩ Eᶜ, W.isOpen.inter hE.isOpen_compl⟩
    let B : X.Opens := ⟨Dᶜ, hD.isOpen_compl⟩
    D ⊆ (A : Set X) ∧ A ⊔ B = ⊤ ∧ (D ∪ E) ∩ (A : Set X) = D := by
  let A : X.Opens := ⟨(W : Set X) ∩ Eᶜ, W.isOpen.inter hE.isOpen_compl⟩
  let B : X.Opens := ⟨Dᶜ, hD.isOpen_compl⟩
  have hDW : D ⊆ (W : Set X) :=
    nativeSameFOriginalClosedSubset_le_window_of_fibre_support f hclosed D hD W hW
  have hA : D ⊆ (A : Set X) := fun _ hx => ⟨hDW hx, Set.disjoint_left.mp hd hx⟩
  change D ⊆ (A : Set X) ∧ A ⊔ B = ⊤ ∧ (D ∪ E) ∩ (A : Set X) = D
  refine ⟨hA, ?_, ?_⟩
  · apply SetLike.ext
    intro x
    constructor
    · intro _
      trivial
    · intro _
      by_cases hx : x ∈ D
      · exact Or.inl (hA hx)
      · exact Or.inr hx
  · ext x
    constructor
    · intro hx
      change (x ∈ D ∪ E) ∧ (x ∈ (W : Set X) ∧ x ∉ E) at hx
      exact hx.1.elim id (fun hy => (hx.2.2 hy).elim)
    · intro hx
      exact ⟨Or.inl hx, hA hx⟩

#print axioms nativeSameFOriginalClosedFibre_clopen_support_unique
#print axioms nativeSameFOriginalClosedFibre_clopen_cartier_window_cover
end HigherReconstruction.D5ActualAffine
end
