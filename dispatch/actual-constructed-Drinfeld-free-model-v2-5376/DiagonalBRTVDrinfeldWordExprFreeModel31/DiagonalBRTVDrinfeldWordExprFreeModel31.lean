import HigherReconstruction.DiagonalBRTVDrinfeldWordExprStrictMaps31

/-! A constructed exact model on the actual finite expression image:
extension is evaluation at the requested genuine target. No ambient
free quotient or abstract model existence is an input. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.DrinfeldWordExpr31
open DiagonalTower (Cochain Chain)
open DiagonalWeights (twist)
universe u
variable {k : Type u} [Field k] {X : Type (u+1)}
variable {L : Table.{u,u+1,u+1} k X} {Acy : X → Prop}

def exprSmallEps31 (L : Table.{u,u+1,u+1} k X) (Acy : X → Prop) (A : X) (h : Acy A) :
    ExprSmallHom31 L Acy A A (-1) :=
  exprIntoSmall31 (Expr31.epsilon A h)

theorem exprSmallEps_at31 (T : ExprTarget31 L Acy) (A : X) (h : Acy A) :
    exprSmallRead31 T A A (-1) (exprSmallEps31 L Acy A h) = T.epsilon A h :=
  exprIntoSmall_read31 T (Expr31.epsilon A h)

theorem exprSmallEps_d31 (L : Table.{u,u+1,u+1} k X) (Acy : X → Prop) (A : X) (h : Acy A) :
    ((exprSmallTable31 L Acy).hom A A).d (-1) (exprSmallEps31 L Acy A h) =
      (exprSmallTable31 L Acy).id A := by
  apply exprSmall_ext31
  intro T
  change exprSmallRead31 T A A 0 (exprSmallD31 L Acy A A (-1) (exprSmallEps31 L Acy A h)) =
    exprSmallRead31 T A A 0 (exprSmallId31 L Acy A)
  refine (exprSmallD_at31 T A A (-1) (exprSmallEps31 L Acy A h)).trans ?_
  rw [exprSmallEps_at31,exprSmallId_at31]
  exact T.d_epsilon A h

def exprSmallFreeModel31 (L : Table.{u,u+1,u+1} k X) (Acy : X → Prop) :
    ExactDrinfeldFreeModel31.{u,u+1,u+1,u+1} L Acy where
  dg := exprSmallTable31 L Acy
  ingress := exprIngressFunctor31 L Acy
  epsilon := exprSmallEps31 L Acy
  d_epsilon := exprSmallEps_d31 L Acy
  extend M F G eps deps :=
    let T : ExprTarget31 L Acy := ⟨_,M,F,G,eps,deps⟩
    { extension := exprProjectFunctor31 T
      onSource A B n x := exprIngressLinear_at31 T A B n x
      onEpsilon A h := exprSmallEps_at31 T A h }

#print axioms exprSmallEps31
#print axioms exprSmallEps_at31
#print axioms exprSmallEps_d31
#print axioms exprSmallFreeModel31
end HigherReconstruction.PointRecovery.Morita.Table.DrinfeldWordExpr31
end
