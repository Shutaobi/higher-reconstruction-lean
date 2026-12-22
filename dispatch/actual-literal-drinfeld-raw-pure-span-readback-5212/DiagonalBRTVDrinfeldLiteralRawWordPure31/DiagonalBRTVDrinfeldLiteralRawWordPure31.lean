import HigherReconstruction.DiagonalBRTVDrinfeldLiteralRawWordEval31

/-! The actual marked tensor coefficient is read as the original
head times the chosen epsilon times the actual shorter evaluation. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.ExactDrinfeldFreeModel31
open scoped DirectSum TensorProduct Classical
universe u
variable {k : Type u} [Field k] {X : Type (u+1)}
variable {L : Table.{u,u+1,u+1} k X} {Acy : X → Prop}
variable (Q : ExactDrinfeldFreeModel31 L Acy)

abbrev literalRawBlockCell31 (L : Table.{u,u+1,u+1} k X) (Acy : X → Prop)
    (n : ℕ) (A B : X) (q : ℤ) (i : literalRawStepIdx31 Acy) :=
  (L.hom i.1.val B).X (q+1-i.2) ⊗[k] (literalRawBlock31 L Acy n A i.1.val i.2).V

private theorem literalWord_toModule_lof31 {J W : Type (u+1)} [AddCommGroup W] [Module k W]
    {V : J → Type (u+1)} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    (d₁ d₂ : DecidableEq J) (f : ∀ i, V i →ₗ[k] W) (i : J) (x : V i) :
    (letI : DecidableEq J := d₁; DirectSum.toModule k J W f)
      ((letI : DecidableEq J := d₂; DirectSum.lof k J V i) x) = f i x := by
  have e : d₂ = d₁ := by
    funext a b
    exact Subsingleton.elim _ _
  subst d₂
  letI : DecidableEq J := d₁
  simp only [DirectSum.toModule_lof]

theorem literalRawBlockEval_pure31
    (n : ℕ) (A B : X) (q : ℤ) (i : literalRawStepIdx31 Acy)
    (x : (L.hom i.1.val B).X (q+1-i.2)) (y : (literalRawBlock31 L Acy n A i.1.val i.2).V) :
    Q.literalRawBlockEval31 (n+1) A B q
      (DirectSum.lof k (literalRawStepIdx31 Acy) (literalRawBlockCell31 L Acy n A B q) i (x ⊗ₜ[k] y)) =
    Q.dg.m (show (q+1-i.2)+(-1+i.2)=q by omega) ((Q.ingress.map i.1.val B).app (q+1-i.2) x)
      (Q.dg.m (show (-1:ℤ)+i.2=-1+i.2 from rfl) (Q.epsilon i.1.val i.1.property)
        (Q.literalRawBlockEval31 n A i.1.val i.2 y)) := by
  let row (j : literalRawStepIdx31 Acy) :
      literalRawBlockCell31 L Acy n A B q j →ₗ[k] (Q.dg.hom A B).X q :=
    TensorProduct.lift (Q.literalRawStepEval31 A B q j (Q.literalRawBlockEval31 n A j.1.val j.2))
  have h : Q.literalRawBlockEval31 (n+1) A B q
      (DirectSum.lof k (literalRawStepIdx31 Acy) (literalRawBlockCell31 L Acy n A B q) i (x ⊗ₜ[k] y)) =
      row i (x ⊗ₜ[k] y) := by
    rw [literalRawBlockEval31]
    exact literalWord_toModule_lof31 _ _ row i _
  exact h.trans (by
    simp only [row,TensorProduct.lift.tmul,literalRawStepEval31,LinearMap.compl₁₂_apply,LinearMap.comp_apply])

#print axioms literalRawBlockEval_pure31
end HigherReconstruction.PointRecovery.Morita.Table.ExactDrinfeldFreeModel31
end
