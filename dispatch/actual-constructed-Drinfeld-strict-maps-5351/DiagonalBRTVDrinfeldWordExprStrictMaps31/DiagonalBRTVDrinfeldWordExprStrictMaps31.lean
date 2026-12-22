import HigherReconstruction.DiagonalBRTVDrinfeldWordExprSmallTable31

/-! Strict original source ingress into the expression image and strict
evaluation back to every specified target, with actual pointwise reads. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.DrinfeldWordExpr31
open DiagonalTower (Cochain Chain)
open DiagonalWeights (twist)
universe u
variable {k : Type u} [Field k] {X : Type (u+1)}
variable {L : Table.{u,u+1,u+1} k X} {Acy : X → Prop}

def exprProjectChain31 (T : ExprTarget31 L Acy) (A B : X) :
    Chain (exprSmallComplex31 L Acy A B) (T.dg.hom (T.onObj A) (T.onObj B)) where
  app n := exprSmallRead31 T A B n
  comm n x := (exprSmallD_at31 T A B n x).symm

def exprProjectFunctor31 (T : ExprTarget31 L Acy) :
    StrictConeFunctor31 (exprSmallTable31 L Acy) T.dg T.onObj where
  map := exprProjectChain31 T
  unit A := exprSmallId_at31 T A
  comp e f g := exprSmallComp_at31 T e f g

def exprIngressLinear31 (L : Table.{u,u+1,u+1} k X) (Acy : X → Prop) (A B : X) (n : ℤ) :
    (L.hom A B).X n →ₗ[k] ExprSmallHom31 L Acy A B n where
  toFun f := exprIntoSmall31 (Expr31.source A B n f)
  map_add' f g := by
    apply exprSmall_ext31
    intro T
    rw [map_add (exprSmallRead31 T A B n)]
    change exprSmallRead31 T A B n (exprIntoSmall31 (Expr31.source A B n (f+g))) =
      exprSmallRead31 T A B n (exprIntoSmall31 (Expr31.source A B n f)) +
        exprSmallRead31 T A B n (exprIntoSmall31 (Expr31.source A B n g))
    rw [exprIntoSmall_read31,exprIntoSmall_read31,exprIntoSmall_read31]
    exact map_add ((T.ingress.map A B).app n) f g
  map_smul' a f := by
    apply exprSmall_ext31
    intro T
    rw [map_smul (exprSmallRead31 T A B n)]
    change exprSmallRead31 T A B n (exprIntoSmall31 (Expr31.source A B n (a • f))) =
      a • exprSmallRead31 T A B n (exprIntoSmall31 (Expr31.source A B n f))
    rw [exprIntoSmall_read31,exprIntoSmall_read31]
    exact map_smul ((T.ingress.map A B).app n) a f

theorem exprIngressLinear_at31 (T : ExprTarget31 L Acy) (A B : X) (n : ℤ) (x : (L.hom A B).X n) :
    exprSmallRead31 T A B n (exprIngressLinear31 L Acy A B n x) = (T.ingress.map A B).app n x :=
  exprIntoSmall_read31 T (Expr31.source A B n x)

def exprIngressChain31 (L : Table.{u,u+1,u+1} k X) (Acy : X → Prop) (A B : X) :
    Chain (L.hom A B) (exprSmallComplex31 L Acy A B) where
  app := exprIngressLinear31 L Acy A B
  comm n x := by
    apply exprSmall_ext31
    intro T
    change exprSmallRead31 T A B (n+1) (exprSmallD31 L Acy A B n (exprIngressLinear31 L Acy A B n x)) =
      exprSmallRead31 T A B (n+1) (exprIngressLinear31 L Acy A B (n+1) ((L.hom A B).d n x))
    rw [exprSmallD_at31,exprIngressLinear_at31,exprIngressLinear_at31]
    exact (T.ingress.map A B).comm n x

def exprIngressFunctor31 (L : Table.{u,u+1,u+1} k X) (Acy : X → Prop) :
    StrictConeFunctor31 L (exprSmallTable31 L Acy) (fun A : X => A) where
  map := exprIngressChain31 L Acy
  unit _ := rfl
  comp := by
    intro A B C p q n e f g
    apply exprSmall_ext31
    intro T
    change exprSmallRead31 T A C n (exprIngressLinear31 L Acy A C n (L.m e f g)) =
      exprSmallRead31 T A C n
        (exprSmallComp31 e (exprIngressLinear31 L Acy B C p f) (exprIngressLinear31 L Acy A B q g))
    rw [exprSmallComp_at31,exprIngressLinear_at31,exprIngressLinear_at31,exprIngressLinear_at31]
    exact T.ingress.comp e f g

#print axioms exprProjectChain31
#print axioms exprProjectFunctor31
#print axioms exprIngressLinear31
#print axioms exprIngressLinear_at31
#print axioms exprIngressChain31
#print axioms exprIngressFunctor31
end HigherReconstruction.PointRecovery.Morita.Table.DrinfeldWordExpr31
end
