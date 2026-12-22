import HigherReconstruction.PeifferOrdBase

/-! # Prepend a projective term to a resolution
This modifies the cone of the augmentation: the coefficient term is
now F, and the first differential is the composite i ∘ ε. -/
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

def prod : RightAct k Λ (F × D.X) where
  act := {
    toFun q := ((single P F).action.act q).prodMap (D.dg.action.act q)
    map_add' q r := by
      apply LinearMap.ext
      intro z
      simp only [map_add,LinearMap.prodMap_apply,LinearMap.add_apply]
      rfl
    map_smul' a q := by
      apply LinearMap.ext
      intro z
      simp only [map_smul,LinearMap.prodMap_apply,LinearMap.smul_apply,RingHom.id_apply]
      rfl }
  one z := Prod.ext ((single P F).action.one z.1) (D.dg.action.one z.2)
  mul q r z := Prod.ext ((single P F).action.mul q r z.1) (D.dg.action.mul q r z.2)

theorem headLin (z : D.X) (q : Λ) :
    i (D.ε (D.dg.action.act q z)) = (single P F).action.act q (i (D.ε z)) := by
  rw [D.ε_act,action]
  exact map_smul i (op (P.π q)) (D.ε z)

theorem headGrade {j : ℤ} {z : D.X} (hz : z ∈ D.dg.weight j) :
    i (D.ε z) ∈ (single P F).weight j := by
  by_cases a : j=0
  · subst j; exact at_zero _
  · rw [D.ε_zero a hz,map_zero];exact Submodule.zero_mem _

def prepend : Target P (F × D.X) where
  action := prod D
  δ := ((i.restrictScalars k).comp (D.ε.comp (LinearMap.snd k F D.X))).prod
    (-(D.dg.δ.comp (LinearMap.snd k F D.X)))
  weight j := ((single P F).weight j).prod (D.dg.weight (j+1))
  square z := by
    change (i (D.ε (-D.dg.δ z.2)), -D.dg.δ (-D.dg.δ z.2)) = (0,0)
    simp [D.chain,D.dg.square]
  δ_grade j z hz := by
    refine ⟨headGrade i D hz.2,?_⟩
    exact Submodule.neg_mem _ (D.dg.δ_grade (j+1) z.2 hz.2)
  act_grade j z hz a := by
    refine ⟨(single P F).act_grade j z.1 hz.1 a,?_⟩
    rw [show j+(M.g a + 1)+1=j+1+(M.g a+1) by omega]
    exact D.dg.act_grade (j+1) z.2 hz.2 a
  leibniz j z hz q := by
    apply Prod.ext
    · change i (D.ε (D.dg.action.act q z.2)) =
        (single P F).action.act q (i (D.ε z.2)) +
        koszulSign k j • (single P F).action.act (P.dQ q) z.1
      rw [headLin,action _ (P.dQ q),P.π_dQ,op_zero,zero_smul,smul_zero,add_zero]
    · change -D.dg.δ (D.dg.action.act q z.2) =
        D.dg.action.act q (-D.dg.δ z.2) + koszulSign k j • D.dg.action.act (P.dQ q) z.2
      rw [D.dg.leibniz (j+1) _ hz.2,← neg_sign,neg_smul,map_neg]
      abel

theorem δ_pair (x : F) (z : D.X) :
    (prepend i D).δ (x,z) = (i (D.ε z),-D.dg.δ z) := rfl

theorem act_pair (x : F) (z : D.X) (q : Λ) :
    (prepend i D).action.act q (x,z) =
      ((single P F).action.act q x,D.dg.action.act q z) := rfl

theorem grade_pair (j : ℤ) (x : F) (z : D.X) :
    (x,z) ∈ (prepend i D).weight j ↔
      x ∈ (single P F).weight j ∧ z ∈ D.dg.weight (j+1) := Iff.rfl

#print axioms prepend
end HigherReconstruction.PeifferBar.NCCR.Ord

