import HigherReconstruction.PeifferOrdTail

/-! # K-projectivity survives adjoining a projective head term -/
noncomputable section
namespace HigherReconstruction.PeifferBar.NCCR.Ord
open HHPrimitive COS HHBarMap MulOpposite
open BarTriangular BarDesuspension BarCoderivation
universe u
variable {k Λ I X Y : Type u} [Field k] [Ring Λ] [Algebra k Λ]
  {M : Model k I Λ} {P : DGSide M Λ}
  [AddCommGroup X] [Module k X] [Module Λᵐᵒᵖ X] [IsScalarTower k Λᵐᵒᵖ X]
  [AddCommGroup Y] [Module k Y]

variable {F : Type u} [AddCommGroup F] [Module k F] [Module Λᵐᵒᵖ F] [IsScalarTower k Λᵐᵒᵖ F]
  (i : X →ₗ[Λᵐᵒᵖ] F) (D : Resolution P (rightAct k Λ X))

variable (h : Shape P) [Module.Projective Λᵐᵒᵖ F]

include h in
theorem primitive_head (W : Target P Y) (ac : W.Acyclic) (p : ℤ)
    (f : (F × D.X) →ₗ[k] Y) (hf : (prepend i D).GrMap W p f)
    (df : ∀ x, W.δ (f x) = koszulSign k p • f ((prepend i D).δ x)) :
    ∃ g : F →ₗ[k] Y, (single P F).GrMap W (p-1) g ∧ ∀ x, W.δ (g x) = f (x,0) := by
  let v := f.comp (LinearMap.inl k F D.X)
  have hv : (single P F).GrMap W p v := by
    constructor
    · intro x b
      have eq := hf.1 (x,0) b
      rw [act_pair,map_zero] at eq
      exact eq
    · intro j x hx
      exact hf.2 j (x,0) ⟨hx,Submodule.zero_mem _⟩
  have cv : ∀ x, W.δ (v x) = koszulSign k p • v ((single P F).δ x) := by
    intro x
    change W.δ (f (x,0)) = koszulSign k p • f (0,0)
    rw [df,δ_pair,map_zero,map_zero,map_zero,neg_zero]
  obtain ⟨g,m,e⟩ := single_projective (X:=F) h Y W ac p v hv cv
  refine ⟨g,m,fun x => ?_⟩
  have d := e x
  change W.δ (g x) - koszulSign k (p-1) • g 0 = f (x,0) at d
  rwa [map_zero,smul_zero,sub_zero] at d

include h in
theorem projective_prepend : (prepend i D).KProjective := by
  intro Y _ _ W ac p f hf df
  obtain ⟨g,m,e⟩ := primitive_head i D h W ac p f hf df
  obtain ⟨v,n,t⟩ := D.projective Y W ac (p-1) (correction i D f g p)
    (graded_correction i D f g hf m) (cycle_correction i D f g df e)
  let a := g.coprod v
  have app (x : F) (z : D.X) : a (x,z) = g x + v z := rfl
  refine ⟨a,⟨?_,?_⟩,?_⟩
  · rintro ⟨x,z⟩ b
    rw [act_pair,app,app,m.1,n.1,map_add]
  · rintro j ⟨x,z⟩ hz
    rw [grade_pair] at hz
    have w := n.2 (j+1) z hz.2
    rw [show j+1+(p-1-1)=j+(p-1) by omega] at w
    rw [app]
    exact Submodule.add_mem _ (m.2 j x hz.1) w
  · rintro ⟨x,z⟩
    have u := t z
    have hs := congrArg Neg.neg (sign_step k (p-1))
    rw [neg_neg] at hs
    rw [correct_apply, ← hs, neg_smul] at u
    rw [app,map_add,e,δ_pair,app,map_neg,smul_add,smul_neg,decompose D f x z,
      sub_eq_iff_eq_add.mp u]
    abel

#print axioms projective_prepend
end HigherReconstruction.PeifferBar.NCCR.Ord

