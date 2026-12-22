import HigherReconstruction.FRPresent

/-!
# Marked algebra equivalences transport ordinary presentations
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer
open Edge Vanish
universe u
variable {R : Type u} [CommRing R] {S : Type u} [Ring S] [Algebra R S]
  {b : Weyl.Vec R} {I : Ideal R}
  {B : Type u} [Ring B] [Algebra R B] {D : Diagram b B}



namespace Presented
variable (p : Presented D) (H : Diagram b S) (e : B ≃ₐ[R] S)
  (he : ∀ i, e (D.E i) = H.E i) (ha : ∀ a, e (D.X a) = H.X a)

include p he ha in
theorem transport (h : Full H) : Presented H where
  one := h
  property L hL := by
    refine ⟨(p.lift L hL).comp e.symm.toAlgHom,⟨?_,?_⟩,?_⟩
    · intro i
      rw [←he,AlgHom.comp_apply,AlgEquiv.coe_algHom,e.symm_apply_apply,p.lift_e]
    · intro a
      rw [←ha,AlgHom.comp_apply,AlgEquiv.coe_algHom,e.symm_apply_apply,p.lift_a]
    · rintro f ⟨fe,fa⟩
      have hc : f.comp e.toAlgHom = p.lift L hL := by
        apply p.ext
        · intro i;rw [AlgHom.comp_apply,AlgEquiv.coe_algHom,he,fe,p.lift_e]
        · intro a;rw [AlgHom.comp_apply,AlgEquiv.coe_algHom,ha,fa,p.lift_a]
      apply AlgHom.ext
      intro y
      obtain ⟨x,rfl⟩ := e.surjective y
      rw [AlgHom.comp_apply,AlgEquiv.coe_algHom,e.symm_apply_apply]
      exact DFunLike.congr_fun hc x

def change (q : Presented H) : B ≃ₐ[R] S :=
  AlgEquiv.ofAlgHom (p.lift H q.one) (q.lift D p.one)
    (q.ext _ _ (by intro i;rw [AlgHom.comp_apply,q.lift_e,p.lift_e];rfl)
      (by intro a;rw [AlgHom.comp_apply,q.lift_a,p.lift_a];rfl))
    (p.ext _ _ (by intro i;rw [AlgHom.comp_apply,p.lift_e,q.lift_e];rfl)
      (by intro a;rw [AlgHom.comp_apply,p.lift_a,q.lift_a];rfl))

end Presented
#print axioms Presented.transport
#print axioms Presented.change
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

