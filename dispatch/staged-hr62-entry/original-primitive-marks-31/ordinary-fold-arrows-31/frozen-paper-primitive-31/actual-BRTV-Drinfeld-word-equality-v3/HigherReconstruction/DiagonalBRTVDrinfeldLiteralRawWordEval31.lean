import HigherReconstruction.DiagonalBRTVDrinfeldLiteralRawBlock31

/-! Evaluation of the literal graded tensor words into the same given
dg table. Each head, epsilon and earlier block uses the original
ingress, the specified marked contraction, and the actual product. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.ExactDrinfeldFreeModel31
open scoped DirectSum TensorProduct
universe u
variable {k : Type u} [Field k] {X : Type (u+1)}
variable {L : Table.{u,u+1,u+1} k X} {Acy : X → Prop}
variable (Q : ExactDrinfeldFreeModel31 L Acy)

def literalRawStepEval31 {M : Type (u+1)} [AddCommGroup M] [Module k M]
    (A B : X) (q : ℤ) (i : literalRawStepIdx31 Acy)
    (e : M →ₗ[k] (Q.dg.hom A i.1.val).X i.2) :
    (L.hom i.1.val B).X (q+1-i.2) →ₗ[k] M →ₗ[k] (Q.dg.hom A B).X q :=
  (Q.dg.m (a:=A) (b:=i.1.val) (c:=B) (show (q+1-i.2)+(-1+i.2)=q by omega)).compl₁₂
    ((Q.ingress.map i.1.val B).app (q+1-i.2))
    ((Q.dg.m (a:=A) (b:=i.1.val) (c:=i.1.val) (show (-1:ℤ)+i.2=-1+i.2 from rfl)
      (Q.epsilon i.1.val i.1.property)).comp e)

def literalRawBlockEval31 :
    (n : ℕ) → (A B : X) → (q : ℤ) →
      (literalRawBlock31 L Acy n A B q).V →ₗ[k] (Q.dg.hom A B).X q
  | 0,A,B,q => (Q.ingress.map A B).app q
  | n+1,A,B,q => by
    classical
    exact DirectSum.toModule k _ _ (fun i => TensorProduct.lift
      (Q.literalRawStepEval31 A B q i (literalRawBlockEval31 n A i.1.val i.2)))

def literalRawWordEval31 (A B : X) (q : ℤ) :
    literalRawWord31 L Acy A B q →ₗ[k] (Q.dg.hom A B).X q :=
  DirectSum.toModule k _ _ (fun n => Q.literalRawBlockEval31 n A B q)

#print axioms literalRawStepEval31
#print axioms literalRawBlockEval31
#print axioms literalRawWordEval31
end HigherReconstruction.PointRecovery.Morita.Table.ExactDrinfeldFreeModel31
end
