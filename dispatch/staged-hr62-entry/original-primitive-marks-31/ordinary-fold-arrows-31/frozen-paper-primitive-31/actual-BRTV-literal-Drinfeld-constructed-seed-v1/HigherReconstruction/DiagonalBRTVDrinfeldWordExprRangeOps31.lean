import HigherReconstruction.DiagonalBRTVDrinfeldWordExprRange31
import HigherReconstruction.DiagonalBRTVDrinfeldWordExprEvalDiff31

/-! The actual differential and composition preserve simultaneous
expression evaluation, because the witnesses are the signed expression
differential and composition themselves. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.DrinfeldWordExpr31
open DiagonalTower (Cochain Chain)
open DiagonalWeights (twist)
universe u
variable {k : Type u} [Field k] {X : Type (u+1)}
variable {L : Table.{u,u+1,u+1} k X} {Acy : X → Prop}

def exprRangeRead31 (T : ExprTarget31 L Acy) (A B : X) (n : ℤ) :
    exprRange31 L Acy A B n →ₗ[k] (T.dg.hom (T.onObj A) (T.onObj B)).X n where
  toFun x := x.val T
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem exprRange_ext31 {A B : X} {n : ℤ} {f g : exprRange31 L Acy A B n}
    (h : ∀ T : ExprTarget31 L Acy, exprRangeRead31 T A B n f = exprRangeRead31 T A B n g) :
    f = g := Subtype.ext (funext h)

def exprRangeD31 (A B : X) (n : ℤ) :
    exprRange31 L Acy A B n →ₗ[k] exprRange31 L Acy A B (n+1) where
  toFun z := ⟨fun T => (T.dg.hom (T.onObj A) (T.onObj B)).d n (z.val T), by
    obtain ⟨x,hx⟩ := z.property
    refine ⟨exprD31 x,?_⟩
    funext T
    exact (exprEval_d31 T x).trans
      (congrArg ((T.dg.hom (T.onObj A) (T.onObj B)).d n) (congrFun hx T))⟩
  map_add' f g := by
    apply exprRange_ext31
    intro T
    exact map_add ((T.dg.hom (T.onObj A) (T.onObj B)).d n) (f.val T) (g.val T)
  map_smul' a f := by
    apply exprRange_ext31
    intro T
    exact map_smul ((T.dg.hom (T.onObj A) (T.onObj B)).d n) a (f.val T)

theorem exprRangeD_at31 (T : ExprTarget31 L Acy) (A B : X) (n : ℤ) (x : exprRange31 L Acy A B n) :
    exprRangeRead31 T A B (n+1) (exprRangeD31 A B n x) =
      (T.dg.hom (T.onObj A) (T.onObj B)).d n (exprRangeRead31 T A B n x) := rfl

def exprRangeComp31 {A B C : X} {p q n : ℤ} (e : p+q=n) :
    exprRange31 L Acy B C p →ₗ[k] exprRange31 L Acy A B q →ₗ[k] exprRange31 L Acy A C n where
  toFun f := {
    toFun g := ⟨fun T => T.dg.m e (f.val T) (g.val T),by
      obtain ⟨x,hx⟩ := f.property
      obtain ⟨y,hy⟩ := g.property
      refine ⟨Expr31.comp e x y,?_⟩
      funext T
      exact congrArg₂ (fun u v => T.dg.m e u v) (congrFun hx T) (congrFun hy T)⟩
    map_add' g h := by
      apply exprRange_ext31
      intro T
      exact map_add (T.dg.m e (f.val T)) (g.val T) (h.val T)
    map_smul' a g := by
      apply exprRange_ext31
      intro T
      exact map_smul (T.dg.m e (f.val T)) a (g.val T) }
  map_add' f g := by
    apply LinearMap.ext
    intro h
    apply exprRange_ext31
    intro T
    exact congrArg (fun m : (T.dg.hom (T.onObj A) (T.onObj B)).X q →ₗ[k]
        (T.dg.hom (T.onObj A) (T.onObj C)).X n => m (h.val T))
      (map_add (T.dg.m e) (f.val T) (g.val T))
  map_smul' a f := by
    apply LinearMap.ext
    intro g
    apply exprRange_ext31
    intro T
    exact congrArg (fun m : (T.dg.hom (T.onObj A) (T.onObj B)).X q →ₗ[k]
        (T.dg.hom (T.onObj A) (T.onObj C)).X n => m (g.val T))
      (map_smul (T.dg.m e) a (f.val T))

theorem exprRangeComp_at31 (T : ExprTarget31 L Acy) {A B C : X} {p q n : ℤ} (e : p+q=n)
    (f : exprRange31 L Acy B C p) (g : exprRange31 L Acy A B q) :
    exprRangeRead31 T A C n (exprRangeComp31 e f g) =
      T.dg.m e (exprRangeRead31 T B C p f) (exprRangeRead31 T A B q g) := rfl

#print axioms exprRangeRead31
#print axioms exprRange_ext31
#print axioms exprRangeD31
#print axioms exprRangeD_at31
#print axioms exprRangeComp31
#print axioms exprRangeComp_at31
end HigherReconstruction.PointRecovery.Morita.Table.DrinfeldWordExpr31
end
