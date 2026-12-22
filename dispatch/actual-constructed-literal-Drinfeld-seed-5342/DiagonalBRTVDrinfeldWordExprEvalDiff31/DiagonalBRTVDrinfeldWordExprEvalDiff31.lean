import HigherReconstruction.DiagonalBRTVDrinfeldWordExprSyntax31

/-! The expression differential reads the actual differential in
every strict target with the specified contractions. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.DrinfeldWordExpr31
open DiagonalTower (Cochain Chain)
open DiagonalWeights (twist)
universe u
variable {k : Type u} [Field k] {X : Type (u+1)}
variable {L : Table.{u,u+1,u+1} k X} {Acy : X → Prop}

theorem exprEval_twist31 (T : ExprTarget31 L Acy) (p : ℤ)
    {A B : X} {n : ℤ} (f : Expr31 L Acy A B n) :
    exprEval31 T (exprTwist31 p f) = twist p (exprEval31 T f) := by
  unfold exprTwist31 twist
  split
  · rfl
  · exact neg_one_smul k (exprEval31 T f)

theorem exprEval_d31 (T : ExprTarget31 L Acy)
    {A B : X} {n : ℤ} (f : Expr31 L Acy A B n) :
    exprEval31 T (exprD31 f) = (T.dg.hom (T.onObj A) (T.onObj B)).d n (exprEval31 T f) := by
  induction f with
  | source A B n f => exact ((T.ingress.map A B).comm n f).symm
  | epsilon A h => exact (T.ingress.unit A).trans (T.d_epsilon A h).symm
  | zero A B n => exact (map_zero ((T.dg.hom (T.onObj A) (T.onObj B)).d n)).symm
  | @add A B n f g hf hg =>
    change exprEval31 T (exprD31 f) + exprEval31 T (exprD31 g) =
      (T.dg.hom (T.onObj A) (T.onObj B)).d n (exprEval31 T f + exprEval31 T g)
    rw [hf,hg,map_add]
  | @smul a A B n f hf =>
    change a • exprEval31 T (exprD31 f) =
      (T.dg.hom (T.onObj A) (T.onObj B)).d n (a • exprEval31 T f)
    rw [hf,map_smul]
  | @comp A B C p q n e f g hf hg =>
    change T.dg.m (show p+1+q=n+1 by omega) (exprEval31 T (exprD31 f)) (exprEval31 T g) +
      exprEval31 T (exprTwist31 p (Expr31.comp (show p+(q+1)=n+1 by omega) f (exprD31 g))) =
        (T.dg.hom (T.onObj A) (T.onObj C)).d n (T.dg.m e (exprEval31 T f) (exprEval31 T g))
    rw [hf,exprEval_twist31,T.dg.leibniz e]
    exact congrArg (fun z => T.dg.m (show p+1+q=n+1 by omega)
      ((T.dg.hom (T.onObj B) (T.onObj C)).d p (exprEval31 T f)) (exprEval31 T g) +
        twist p (T.dg.m (show p+(q+1)=n+1 by omega) (exprEval31 T f) z)) hg

#print axioms exprEval_twist31
#print axioms exprEval_d31
end HigherReconstruction.PointRecovery.Morita.Table.DrinfeldWordExpr31
end
