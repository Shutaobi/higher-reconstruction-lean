import HigherReconstruction.DiagonalBRTVDrinfeldLiteralRawWordBasicRead31

/-! Attaching the *specified* epsilon to a raw word inserts the original
unit as new head. This uses exactly the one marked summand and no
assumed surjectivity of the quotient carrier. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.ExactDrinfeldFreeModel31
open scoped DirectSum TensorProduct Classical
universe u
variable {k : Type u} [Field k] {X : Type (u+1)}
variable {L : Table.{u,u+1,u+1} k X} {Acy : X → Prop}
variable (Q : ExactDrinfeldFreeModel31.{u,u+1,u+1,u+1} L Acy)

theorem literalRawEpsilon_mul_block_mem31 (n : ℕ) {A B : X} {q m : ℤ}
    (e : -1+q=m) (hB : Acy B) (x : (literalRawBlock31 L Acy n A B q).V) :
    Q.dg.m e (Q.epsilon B hB) (Q.literalRawBlockEval31 n A B q x) ∈
      (LinearMap.range (Q.literalRawWordEval31 A B m)) := by
  subst m
  let i : literalRawStepIdx31 Acy := (⟨B,hB⟩,q)
  have e0 : (0:ℤ) = (-1+q)+1-i.2 := by
    change (0:ℤ) = (-1+q)+1-q
    omega
  let w := literalRawBlockPureIn31 n A B (-1+q) i (e0 ▸ L.id B) x
  refine ⟨literalRawWordIn31 A B (-1+q) (n+1) w,
    (Q.literalRawWordEval_in31 A B (-1+q) (n+1) w).trans ?_⟩
  have h := Q.literalRawBlockEval_pure_cast31 n A B (-1+q) i 0 e0 (L.id B) x
  change Q.literalRawBlockEval31 (n+1) A B (-1+q) w =
    Q.dg.m (zero_add (-1+q)) ((Q.ingress.map B B).app 0 (L.id B))
      (Q.dg.m rfl (Q.epsilon B hB) (Q.literalRawBlockEval31 n A B q x)) at h
  rw [Q.ingress.unit B] at h
  exact h.trans (Q.dg.unit (Q.dg.m rfl (Q.epsilon B hB) (Q.literalRawBlockEval31 n A B q x))).1

#print axioms literalRawEpsilon_mul_block_mem31
end HigherReconstruction.PointRecovery.Morita.Table.ExactDrinfeldFreeModel31
end
