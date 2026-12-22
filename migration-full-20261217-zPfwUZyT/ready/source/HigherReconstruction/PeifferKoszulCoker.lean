import HigherReconstruction.PeifferKoszulTerm

/-! # Ext³ from the last differential
Boundaries in degree three are precisely the maps extending across
the last differential, including the sign from the cochain convention. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.NCCR.Ord
open HHPrimitive HHBarMap HHArityCone MulOpposite
universe u
variable {k Λ I X Y F : Type u} [Field k] [Ring Λ] [Algebra k Λ]
  {M : Model k I Λ} {P : DGSide M Λ}
  [AddCommGroup X] [Module k X] [Module Λᵐᵒᵖ X] [IsScalarTower k Λᵐᵒᵖ X]
  [AddCommGroup F] [Module k F] [Module Λᵐᵒᵖ F] [IsScalarTower k Λᵐᵒᵖ F]
  [AddCommGroup Y] [Module k Y] [Module Λᵐᵒᵖ Y] [IsScalarTower k Λᵐᵒᵖ Y]


open BarCoderivation
namespace Term
variable {D : Resolution P (rightAct k Λ X)} (t : Term D 3 F) (h : Shape P)
    (b : Bounded D 3)
    {Z : Type u} [AddCommGroup Z] [Module k Z] [Module Λᵐᵒᵖ Z] [IsScalarTower k Λᵐᵒᵖ Z]
    (s : Term D 2 Z) (d : F →ₗ[Λᵐᵒᵖ] Z)
    (link : ∀ x, D.dg.δ (t.i x) = s.i (d x))

def cocycle (Y : Type u) [AddCommGroup Y] [Module k Y] [Module Λᵐᵒᵖ Y] [IsScalarTower k Λᵐᵒᵖ Y] :
    (F →ₗ[Λᵐᵒᵖ] Y) →ₗ[k] LinearMap.ker ((linearResolved D (rightAct k Λ Y)).d (2+1)) :=
  (t.cochains h Y).symm.toLinearMap.codRestrict _ (fun f => by
    haveI : Subsingleton ((linearResolved D (rightAct k Λ Y)).V (2+1+1)) := cochains_zero (rightAct k Λ Y) D b (p:=3+1) (by decide)
    exact LinearMap.mem_ker.mpr (Subsingleton.elim _ _))

def cls (Y : Type u) [AddCommGroup Y] [Module k Y] [Module Λᵐᵒᵖ Y] [IsScalarTower k Λᵐᵒᵖ Y] :
    (F →ₗ[Λᵐᵒᵖ] Y) →ₗ[k] ResolvedH D (rightAct k Λ Y) 3 :=
  (LinearMap.range ((linearResolved D (rightAct k Λ Y)).boundary 2)).mkQ.comp
    (t.cocycle h b Y)

theorem onto : Function.Surjective (t.cls h b Y) := by
  apply Function.Surjective.comp (Submodule.mkQ_surjective _)
  intro u
  exact ⟨t.cochains h Y u.val,Subtype.ext ((t.cochains h Y).symm_apply_apply u.val)⟩

include link in
theorem formula (u : resolvedCochains D (rightAct k Λ Y) 2) (x : F) :
    (t.cochains h Y (resolvedD D (rightAct k Λ Y) 2 u)) x =
      - (s.cochains h Y u) (d x) := by
  change koszulSign k (2+1) • u.val (D.dg.δ (t.i x)) = -u.val (s.i (d x))
  rw [link,show koszulSign k (2+1) = -1 by rfl,neg_one_smul]

include link in
theorem kernel (f : F →ₗ[Λᵐᵒᵖ] Y) :
    t.cls h b Y f = 0 ↔ ∃ g : Z →ₗ[Λᵐᵒᵖ] Y, g.comp d = f := by
  change (LinearMap.range ((linearResolved D (rightAct k Λ Y)).boundary 2)).mkQ
    (t.cocycle h b Y f) = 0 ↔ _
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨u,hu⟩
    have e : resolvedD D (rightAct k Λ Y) 2 u = (t.cochains h Y).symm f :=
      congrArg Subtype.val hu
    refine ⟨-(s.cochains h Y u),LinearMap.ext fun x => ?_⟩
    rw [LinearMap.comp_apply,LinearMap.neg_apply,← t.formula h s d link u x,
      e,LinearEquiv.apply_symm_apply]
  · rintro ⟨g,rfl⟩
    let u := (s.cochains h Y).symm (-g)
    refine ⟨u,Subtype.ext ?_⟩
    change resolvedD D (rightAct k Λ Y) 2 u = (t.cochains h Y).symm (g.comp d)
    apply (t.cochains h Y).injective
    apply LinearMap.ext
    intro x
    rw [t.formula h s d link,LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply,
      LinearMap.neg_apply,neg_neg,LinearMap.comp_apply]

#print axioms onto
#print axioms kernel
end Term
end HigherReconstruction.PeifferBar.NCCR.Ord
