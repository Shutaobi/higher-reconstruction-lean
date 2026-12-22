import HigherReconstruction.DiagonalBRTVDrinfeldLiteralRawWordCarrierRead31
import HigherReconstruction.DiagonalBRTVDrinfeldLiteralRawWordSpan31

/-! The literal carrier identifications imply evaluation surjectivity
by actual coefficient induction. Both models must supply the same
base/epsilon/pure-tensor readbacks; no ordinary localization is used. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.ExactDrinfeldFreeModel31
open scoped DirectSum TensorProduct
universe u
variable {k : Type u} [Field k] {X : Type (u+1)}
variable {L : Table.{u,u+1,u+1} k X} {Acy : X → Prop}
variable {Q : ExactDrinfeldFreeModel31 L Acy}

theorem ActualLiteralCarrierRead31.block_same31 (c : Q.ActualLiteralCarrierRead31) (n : ℕ) :
    ∀ A B q (x : (literalRawBlock31 L Acy n A B q).V),
      c.carrier A B q (literalRawWordIn31 (L:=L) (Acy:=Acy) A B q n x) =
        Q.literalRawBlockEval31 n A B q x := by
  classical
  induction n with
  | zero =>
    intro A B q x
    exact c.base A B q x
  | succ n ih =>
    intro A B q x
    change (⨁ i : literalRawStepIdx31 Acy, literalRawBlockCell31 L Acy n A B q i) at x
    let E := (c.carrier A B q).toLinearMap.comp
      (literalRawWordIn31 (L:=L) (Acy:=Acy) A B q (n+1))
    let F := Q.literalRawBlockEval31 (n+1) A B q
    change E x = F x
    have z : E 0 = F 0 := by rw [map_zero,map_zero]
    have ad : ∀ a b, E a = F a → E b = F b → E (a+b) = F (a+b) := by
      intro a b ha hb
      rw [map_add,map_add,ha,hb]
    refine DirectSum.induction_on x z ?_ ad
    intro i y
    let J := DirectSum.lof k (literalRawStepIdx31 Acy) (literalRawBlockCell31 L Acy n A B q) i
    change E (J y) = F (J y)
    induction y using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact z
    | tmul a b =>
      have h := c.step n A B q i a b
      rw [ih A i.1.val i.2 b] at h
      change c.carrier A B q (literalRawWordIn31 (L:=L) (Acy:=Acy) A B q (n+1)
        (literalRawBlockPureIn31 n A B q i a b)) =
        Q.literalRawBlockEval31 (n+1) A B q
          (DirectSum.lof k (literalRawStepIdx31 Acy) (literalRawBlockCell31 L Acy n A B q) i (a ⊗ₜ[k] b))
      rw [Q.literalRawBlockEval_pure31]
      exact h
    | add a b ha hb => rw [map_add]; exact ad _ _ ha hb

theorem ActualLiteralCarrierRead31.word_same31 (c : Q.ActualLiteralCarrierRead31)
    (A B : X) (q : ℤ) (x : literalRawWord31 L Acy A B q) :
    c.carrier A B q x = Q.literalRawWordEval31 A B q x := by
  classical
  let E := (c.carrier A B q).toLinearMap
  let F := Q.literalRawWordEval31 A B q
  change E x = F x
  have z : E 0 = F 0 := by rw [map_zero,map_zero]
  have ad : ∀ a b, E a = F a → E b = F b → E (a+b) = F (a+b) := by
    intro a b ha hb
    rw [map_add,map_add,ha,hb]
  refine DirectSum.induction_on x z ?_ ad
  intro n y
  change c.carrier A B q (literalRawWordIn31 (L:=L) (Acy:=Acy) A B q n y) =
    Q.literalRawWordEval31 A B q (DirectSum.lof k ℕ (fun n => (literalRawBlock31 L Acy n A B q).V) n y)
  rw [literalRawWordEval31,DirectSum.toModule_lof]
  exact c.block_same31 n A B q y

theorem ActualLiteralCarrierRead31.literalEvalCovers31 (c : Q.ActualLiteralCarrierRead31) :
    Q.ActualLiteralRawEvalCovers31 :=
  fun A B q x => ⟨(c.carrier A B q).symm x,
    (c.word_same31 A B q _).symm.trans ((c.carrier A B q).apply_symm_apply x)⟩

#print axioms ActualLiteralCarrierRead31.block_same31
#print axioms ActualLiteralCarrierRead31.word_same31
#print axioms ActualLiteralCarrierRead31.literalEvalCovers31
end HigherReconstruction.PointRecovery.Morita.Table.ExactDrinfeldFreeModel31
end
