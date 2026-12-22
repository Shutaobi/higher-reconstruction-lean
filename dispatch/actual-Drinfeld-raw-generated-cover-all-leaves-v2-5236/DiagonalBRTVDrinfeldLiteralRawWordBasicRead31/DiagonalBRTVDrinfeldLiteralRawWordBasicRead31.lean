import HigherReconstruction.DiagonalBRTVDrinfeldLiteralRawWordCarrierRead31

/-! Reading the actual length injection and a single marked tensor with
explicit original head degree. No bijection of carriers is used. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.ExactDrinfeldFreeModel31
open scoped DirectSum TensorProduct Classical
universe u
variable {k : Type u} [Field k] {X : Type (u+1)}
variable {L : Table.{u,u+1,u+1} k X} {Acy : X → Prop}
variable (Q : ExactDrinfeldFreeModel31.{u,u+1,u+1,u+1} L Acy)

theorem literalRawWordEval_in31 (A B : X) (q : ℤ) (n : ℕ)
    (x : (literalRawBlock31 L Acy n A B q).V) :
    Q.literalRawWordEval31 A B q (literalRawWordIn31 A B q n x) =
      Q.literalRawBlockEval31 n A B q x := by
  rw [literalRawWordIn31,literalRawWordEval31,DirectSum.toModule_lof]

theorem literalRawBlockEval_pure_cast31
    (n : ℕ) (A B : X) (q : ℤ) (i : literalRawStepIdx31 Acy)
    (p : ℤ) (e : p=q+1-i.2) (x : (L.hom i.1.val B).X p)
    (y : (literalRawBlock31 L Acy n A i.1.val i.2).V) :
    Q.literalRawBlockEval31 (n+1) A B q
      (literalRawBlockPureIn31 n A B q i (e ▸ x) y) =
    Q.dg.m (show p+(-1+i.2)=q by omega) ((Q.ingress.map i.1.val B).app p x)
      (Q.dg.m (show (-1:ℤ)+i.2=-1+i.2 from rfl) (Q.epsilon i.1.val i.1.property)
        (Q.literalRawBlockEval31 n A i.1.val i.2 y)) := by
  subst p
  exact Q.literalRawBlockEval_pure31 n A B q i x y

theorem literalRawWordSource_memRange31 (A B : X) (q : ℤ) (x : (L.hom A B).X q) :
    (Q.ingress.map A B).app q x ∈ (LinearMap.range (Q.literalRawWordEval31 A B q)) :=
  ⟨literalRawWordIn31 A B q 0 x,Q.literalRawWordEval_in31 A B q 0 x⟩

#print axioms literalRawWordEval_in31
#print axioms literalRawBlockEval_pure_cast31
#print axioms literalRawWordSource_memRange31
end HigherReconstruction.PointRecovery.Morita.Table.ExactDrinfeldFreeModel31
end
