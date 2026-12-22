import HigherReconstruction.DiagonalBRTVDrinfeldWordExprSmallOps31

/-! The native-size expression image is a dg table. Every dg law is the
pointwise law in the actual target coordinates, not a free axiom. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.DrinfeldWordExpr31
open DiagonalTower (Cochain Chain)
open DiagonalWeights (twist)
universe u
variable {k : Type u} [Field k] {X : Type (u+1)}
variable {L : Table.{u,u+1,u+1} k X} {Acy : X → Prop}

def exprSmallComplex31 (L : Table.{u,u+1,u+1} k X) (Acy : X → Prop) (A B : X) : Cochain.{u,u+1} k where
  X := ExprSmallHom31 L Acy A B
  d := exprSmallD31 L Acy A B
  dd n x := by
    apply exprSmall_ext31
    intro T
    rw [exprSmallD_at31,exprSmallD_at31,map_zero]
    exact (T.dg.hom (T.onObj A) (T.onObj B)).dd n (exprSmallRead31 T A B n x)

def exprSmallId31 (L : Table.{u,u+1,u+1} k X) (Acy : X → Prop) (A : X) : ExprSmallHom31 L Acy A A 0 :=
  exprIntoSmall31 (Expr31.source A A 0 (L.id A))

theorem exprSmallId_at31 (T : ExprTarget31 L Acy) (A : X) :
    exprSmallRead31 T A A 0 (exprSmallId31 L Acy A) = T.dg.id (T.onObj A) :=
  (exprIntoSmall_read31 T (Expr31.source A A 0 (L.id A))).trans (T.ingress.unit A)

def exprSmallTable31 (L : Table.{u,u+1,u+1} k X) (Acy : X → Prop) : Table.{u,u+1,u+1} k X where
  hom := exprSmallComplex31 L Acy
  id := exprSmallId31 L Acy
  m := exprSmallComp31
  closed A := by
    apply exprSmall_ext31
    intro T
    change exprSmallRead31 T A A 1 (exprSmallD31 L Acy A A 0 (exprSmallId31 L Acy A)) =
      exprSmallRead31 T A A 1 0
    refine (exprSmallD_at31 T A A 0 (exprSmallId31 L Acy A)).trans ?_
    rw [exprSmallId_at31,map_zero,T.dg.closed]
  unit := by
    intro A B p x
    constructor
    · apply exprSmall_ext31
      intro T
      change exprSmallRead31 T A B p (exprSmallComp31 (zero_add p) (exprSmallId31 L Acy B) x) =
        exprSmallRead31 T A B p x
      rw [exprSmallComp_at31,exprSmallId_at31]
      exact (T.dg.unit (exprSmallRead31 T A B p x)).1
    · apply exprSmall_ext31
      intro T
      change exprSmallRead31 T A B p (exprSmallComp31 (add_zero p) x (exprSmallId31 L Acy A)) =
        exprSmallRead31 T A B p x
      rw [exprSmallComp_at31,exprSmallId_at31]
      exact (T.dg.unit (exprSmallRead31 T A B p x)).2
  assoc := by
    intro A B C D p q r n m e h f g z
    apply exprSmall_ext31
    intro T
    change exprSmallRead31 T A D m (exprSmallComp31 h (exprSmallComp31 e f g) z) =
      exprSmallRead31 T A D m (exprSmallComp31 (show p+(q+r)=m by omega) f (exprSmallComp31 rfl g z))
    simp only [exprSmallComp_at31]
    exact T.dg.assoc e h (exprSmallRead31 T C D p f) (exprSmallRead31 T B C q g) (exprSmallRead31 T A B r z)
  leibniz := by
    intro A B C p q n e f g
    apply exprSmall_ext31
    intro T
    change exprSmallRead31 T A C (n+1) (exprSmallD31 L Acy A C n (exprSmallComp31 e f g)) =
      exprSmallRead31 T A C (n+1)
        (exprSmallComp31 (show p+1+q=n+1 by omega) (exprSmallD31 L Acy B C p f) g +
          twist p (exprSmallComp31 (show p+(q+1)=n+1 by omega) f (exprSmallD31 L Acy A B q g)))
    simp only [exprSmallD_at31,exprSmallComp_at31,map_add,DiagonalWeights.twist_map]
    exact T.dg.leibniz e (exprSmallRead31 T B C p f) (exprSmallRead31 T A B q g)

#print axioms exprSmallComplex31
#print axioms exprSmallId31
#print axioms exprSmallId_at31
#print axioms exprSmallTable31
end HigherReconstruction.PointRecovery.Morita.Table.DrinfeldWordExpr31
end
