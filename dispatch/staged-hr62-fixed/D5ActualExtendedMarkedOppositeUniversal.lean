import D5ActualExtendedFromMarkedOpposite
import Mathlib.Algebra.Algebra.Opposite

/-! The complete affine D5 presentation transfers across the same
marked opposite, not merely the displayed relations. Universal
maps are transported by AlgHom.op on both endpoints, reversing
the two extending arrows and every finite arrow without
permuting vertices. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.Extended
open Edge MulOpposite
universe u
variable {R B T : Type u} [CommRing R] [Ring B] [Algebra R B] [Ring T] [Algebra R T] {b : Weyl.Vec R}

def toMarkedOpposite (D : Extended b B) : Extended b Bᵐᵒᵖ where
  E j := op (D.E j)
  X a := op (D.X (rev a))
  U := op D.Z
  Z := op D.U
  ortho j l := by
    apply unop_injective
    change D.E l * D.E j = unop (if j = l then op (D.E j) else 0)
    by_cases h : j = l
    · subst l
      simpa using (D.ortho j j)
    · simp [h, Ne.symm h, D.ortho]
  source a := by
    apply unop_injective
    change D.X (rev a) * D.E (some (src a)) = D.X (rev a)
    simpa only [rev_rev] using D.target (rev a)
  target a := by
    apply unop_injective
    exact D.source (rev a)
  sourceU := by apply unop_injective; exact D.targetZ
  targetU := by apply unop_injective; exact D.sourceZ
  sourceZ := by apply unop_injective; exact D.targetU
  targetZ := by apply unop_injective; exact D.sourceU
  extra := by apply unop_injective; exact D.extra
  first := by apply unop_injective; exact D.first
  second := by apply unop_injective; exact D.second
  fork := by apply unop_injective; exact D.fork
  pos := by apply unop_injective; exact D.pos
  neg := by apply unop_injective; exact D.neg
  one := by apply unop_injective; exact D.one

private def reads (D : Extended b B) (H : Extended b T) (f : B →ₐ[R] T) : Prop :=
  (∀ j, f (D.E j) = H.E j) ∧ (∀ a, f (D.X a) = H.X a) ∧ f D.U = H.U ∧ f D.Z = H.Z

private theorem oppositeReads_iff (D : Extended b Bᵐᵒᵖ) (H : Extended b T) (f : Bᵐᵒᵖ →ₐ[R] Tᵐᵒᵖ) :
    reads D H.toMarkedOpposite f ↔ reads D.ofMarkedOpposite H (AlgHom.unop f) := by
  constructor
  · rintro ⟨he, hx, hu, hz⟩
    refine ⟨fun j => congrArg unop (he j), ?_, congrArg unop hz, congrArg unop hu⟩
    intro a
    have ha := congrArg unop (hx (rev a))
    change unop (f (D.X (rev a))) = H.X (rev (rev a)) at ha
    simpa only [rev_rev] using ha
  · rintro ⟨he, hx, hu, hz⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j
      apply unop_injective
      exact he j
    · intro a
      apply unop_injective
      have ha := hx (rev a)
      change unop (f (D.X (rev (rev a)))) = H.X (rev a) at ha
      simpa only [rev_rev] using ha
    · apply unop_injective
      exact hz
    · apply unop_injective
      exact hu

theorem ofMarkedOpposite_universal (D : Extended b Bᵐᵒᵖ)
    (hD : Universal D) : Universal D.ofMarkedOpposite := by
  intro T _ _ H
  let E : (B →ₐ[R] T) ≃ (Bᵐᵒᵖ →ₐ[R] Tᵐᵒᵖ) := AlgHom.op
  obtain ⟨f, hf, hfuniq⟩ := hD H.toMarkedOpposite
  refine ⟨E.symm f, (oppositeReads_iff D H f).mp hf, ?_⟩
  intro q hq
  have hq' : reads D.ofMarkedOpposite H (E.symm (E q)) := by
    rw [E.symm_apply_apply]
    exact hq
  have heq : E q = f := hfuniq (E q) ((oppositeReads_iff D H (E q)).mpr hq')
  exact E.injective (heq.trans (E.apply_symm_apply f).symm)

#print axioms toMarkedOpposite
#print axioms ofMarkedOpposite_universal
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.Extended
end
