import HigherReconstruction.D5GeoVertexTensor

/-!
# Changing central actions and presentations between scalar extensions
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry


namespace Delete
open scoped TensorProduct
open BalancedModel Cech
variable {B A Λ : Type*} [CommRing B] [Ring A] [Ring Λ] [Algebra B A] [Algebra B Λ]
  {q : Λ →ₐ[B] A} {e : Λ}
  {D : Type*} [CommRing D]

theorem same [Algebra D A] [Algebra D Λ] (h : QuotientBy q e) {p : Λ →ₐ[D] A}
    (eq : ∀ z, p z = q z) : QuotientBy p e := by
  refine ⟨h.idem,(eq e).trans h.kills,?_,?_⟩
  · intro x
    obtain ⟨z,hz⟩ := h.onto x
    exact ⟨z,(eq z).trans hz⟩
  · intro P hz hs ha z hp
    exact h.sums P hz hs ha z ((eq z).symm.trans hp)

theorem transport {Γ : Type*} [Ring Γ] [Algebra D A] [Algebra D Γ]
    (h : QuotientBy q e) (f : Λ ≃+* Γ) (p : Γ →ₐ[D] A) (u : Γ) (hu : f e = u)
    (hp : ∀ z, p (f z) = q z) : QuotientBy p u := by
  subst u
  refine ⟨by rw [← map_mul,h.idem],(hp e).trans h.kills,?_,?_⟩
  · intro y
    obtain ⟨v,hv⟩ := h.onto y
    exact ⟨f v,(hp v).trans hv⟩
  · intro P hz hs ha z hq
    obtain ⟨v,rfl⟩ := f.surjective z
    rw [hp] at hq
    apply h.sums (fun x => P (f x)) _ _ _ v hq
    · rw [map_zero];exact hz
    · intro x y;rw [map_mul,map_mul];exact hs _ _
    · intro x y hx hy;rw [map_add];exact ha _ _ hx hy

variable (O : Type*) [CommRing O] [Algebra B O]
    [Algebra D (O ⊗[B] A)] [Algebra D (O ⊗[B] Λ)]
    (R : Type*) [CommRing R] [Algebra D R]

theorem twice (h : QuotientBy q e) {p : (O ⊗[B] Λ) →ₐ[D] (O ⊗[B] A)}
    (eq : ∀ z, p z = base O q z) :
    QuotientBy (base R p) (vertex D R (vertex B O e)) :=
  tensor R (same (tensor O h) eq)

end Delete

end HigherReconstruction.D5Contact.Formal.Geometry
