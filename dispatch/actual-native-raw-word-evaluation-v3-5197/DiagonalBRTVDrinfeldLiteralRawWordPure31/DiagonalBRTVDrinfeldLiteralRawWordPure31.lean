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

theorem literalRawBlockEval_pure31
    (n : ℕ) (A B : X) (q : ℤ) (i : literalRawStepIdx31 Acy)
    (x : (L.hom i.1.val B).X (q+1-i.2)) (y : (literalRawBlock31 L Acy n A i.1.val i.2).V) :
    Q.literalRawBlockEval31 (n+1) A B q
      (DirectSum.lof k (literalRawStepIdx31 Acy) (literalRawBlockCell31 L Acy n A B q) i (x ⊗ₜ[k] y)) =
    Q.dg.m (show (q+1-i.2)+(-1+i.2)=q by omega) ((Q.ingress.map i.1.val B).app (q+1-i.2) x)
      (Q.dg.m (show (-1:ℤ)+i.2=-1+i.2 from rfl) (Q.epsilon i.1.val i.1.property)
        (Q.literalRawBlockEval31 n A i.1.val i.2 y)) := by
  rw [literalRawBlockEval31,DirectSum.toModule_lof,TensorProduct.lift.tmul,literalRawStepEval31,
    LinearMap.compl₁₂_apply,LinearMap.comp_apply]

#print axioms literalRawBlockEval_pure31
end HigherReconstruction.PointRecovery.Morita.Table.ExactDrinfeldFreeModel31
end
