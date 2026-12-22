import HigherReconstruction.GHPrimitive
import HigherReconstruction.D5GeoPaths

/-!
# A basic McKay frame on the central surface rules out a free pushforward
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Restriction
open Summands FiniteQuotient.Recognition.Periodic
open scoped Classical
universe u
variable {R N : Type u} [CommRing R] [AddCommGroup N] [Module R N]



variable {Γ T : Type u} [Ring Γ] [Ring T]

/-- Restriction to the central surface, with conservative rank on the
connected source. The lifted frame is indexed by the affine vertex set. -/
def McKay (e : Option V → Γ) : Prop :=
  (∀ i, e i * e i = e i) ∧
    ∃ (A : Type u) (_ : Ring A) (X : Type u) (_ : TopologicalSpace X)
      (_ : PreconnectedSpace X) (r : Γ →+* A) (x : X),
      Nonempty (FiberRank r x) ∧ Basic (r ∘ e)

theorem basic_frame {e : Option V → Γ} (m : McKay e) : Basic e := by
  obtain ⟨he,A,ra,X,tx,pc,r,x,⟨f⟩,h⟩ := m
  exact Summands.basic f he h

theorem primitive_image (φ : Γ ≃+* T) {e : Γ} (p : Primitive e) : Primitive (φ e) := by
  refine ⟨by rw [←map_mul,p.1],fun z => p.2.1 (φ.injective (z.trans (map_zero φ).symm)),?_⟩
  intro x h
  obtain ⟨y,rfl⟩ := φ.surjective x
  have pe : Piece e y := by
    unfold Piece at h
    rw [←map_mul,←map_mul,←map_mul] at h
    exact ⟨φ.injective h.1,φ.injective h.2.1,φ.injective h.2.2⟩
  rcases p.2.2 y pe with rfl | rfl
  · exact Or.inl (map_zero _)
  · exact Or.inr rfl

theorem nonfree [IsLocalRing R] [Module.Finite R N] (φ : Γ ≃+* Module.End R N)
    {e : Option V → Γ} (m : McKay e) : ¬Module.Free R N := by
  intro hf
  have a := basic_frame m
  obtain ⟨u,v,hu,hv⟩ := same (primitive_image φ (a.1 none))
    (primitive_image φ (a.1 (some 0)))
  have bad := a.2 none (some 0) ⟨φ.symm u,φ.symm v,
    by rw [←map_mul,hu,φ.symm_apply_apply],
    by rw [←map_mul,hv,φ.symm_apply_apply]⟩
  cases bad

#print axioms basic_frame
#print axioms nonfree
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Restriction

