import HigherReconstruction.DiagonalBRTVDrinfeldWordExprRangeOps31
import Mathlib.Algebra.Module.Shrink

/-! Shrink the small expression image, not the target indexing family.
This retains the native Hom universe and every evaluation coordinate. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.DrinfeldWordExpr31
open DiagonalTower (Cochain Chain)
open DiagonalWeights (twist)
universe u
variable {k : Type u} [Field k] {X : Type (u+1)}
variable {L : Table.{u,u+1,u+1} k X} {Acy : X → Prop}

abbrev ExprSmallHom31 (L : Table.{u,u+1,u+1} k X) (Acy : X → Prop) (A B : X) (n : ℤ) :=
  Shrink.{u+1} (exprRange31 L Acy A B n)

def exprSmallEquiv31 (L : Table.{u,u+1,u+1} k X) (Acy : X → Prop) (A B : X) (n : ℤ) :
    ExprSmallHom31 L Acy A B n ≃ₗ[k] exprRange31 L Acy A B n :=
  Shrink.linearEquiv k (exprRange31 L Acy A B n)

def exprSmallRead31 (T : ExprTarget31 L Acy) (A B : X) (n : ℤ) :
    ExprSmallHom31 L Acy A B n →ₗ[k] (T.dg.hom (T.onObj A) (T.onObj B)).X n :=
  (exprRangeRead31 T A B n).comp (exprSmallEquiv31 L Acy A B n).toLinearMap

theorem exprSmall_ext31 {A B : X} {n : ℤ} {f g : ExprSmallHom31 L Acy A B n}
    (h : ∀ T : ExprTarget31 L Acy, exprSmallRead31 T A B n f = exprSmallRead31 T A B n g) :
    f = g :=
  (exprSmallEquiv31 L Acy A B n).injective (exprRange_ext31 h)

def exprIntoSmall31 {A B : X} {n : ℤ} (x : Expr31 L Acy A B n) : ExprSmallHom31 L Acy A B n :=
  (exprSmallEquiv31 L Acy A B n).symm (exprIntoRange31 x)

theorem exprIntoSmall_read31 (T : ExprTarget31 L Acy) {A B : X} {n : ℤ} (x : Expr31 L Acy A B n) :
    exprSmallRead31 T A B n (exprIntoSmall31 x) = exprEval31 T x := by
  change exprRangeRead31 T A B n ((exprSmallEquiv31 L Acy A B n)
    ((exprSmallEquiv31 L Acy A B n).symm (exprIntoRange31 x))) = exprEval31 T x
  rw [LinearEquiv.apply_symm_apply]
  rfl

def exprSmallD31 (L : Table.{u,u+1,u+1} k X) (Acy : X → Prop) (A B : X) (n : ℤ) :
    ExprSmallHom31 L Acy A B n →ₗ[k] ExprSmallHom31 L Acy A B (n+1) :=
  (exprSmallEquiv31 L Acy A B (n+1)).symm.toLinearMap.comp
    ((exprRangeD31 A B n).comp (exprSmallEquiv31 L Acy A B n).toLinearMap)

theorem exprSmallD_at31 (T : ExprTarget31 L Acy) (A B : X) (n : ℤ) (x : ExprSmallHom31 L Acy A B n) :
    exprSmallRead31 T A B (n+1) (exprSmallD31 L Acy A B n x) =
      (T.dg.hom (T.onObj A) (T.onObj B)).d n (exprSmallRead31 T A B n x) := by
  let E := exprSmallEquiv31 L Acy A B (n+1)
  let Fx := (exprSmallEquiv31 L Acy A B n) x
  change exprRangeRead31 T A B (n+1) (E (E.symm (exprRangeD31 A B n Fx))) =
    (T.dg.hom (T.onObj A) (T.onObj B)).d n (exprRangeRead31 T A B n Fx)
  rw [E.apply_symm_apply]
  exact exprRangeD_at31 T A B n Fx

def exprSmallComp31 {A B C : X} {p q n : ℤ} (e : p+q=n) :
    ExprSmallHom31 L Acy B C p →ₗ[k] ExprSmallHom31 L Acy A B q →ₗ[k] ExprSmallHom31 L Acy A C n where
  toFun f := (exprSmallEquiv31 L Acy A C n).symm.toLinearMap.comp
    ((exprRangeComp31 e (exprSmallEquiv31 L Acy B C p f)).comp (exprSmallEquiv31 L Acy A B q).toLinearMap)
  map_add' f g := by
    apply LinearMap.ext
    intro h
    let U := exprSmallEquiv31 L Acy B C p
    let V := exprSmallEquiv31 L Acy A B q
    let W := (exprSmallEquiv31 L Acy A C n).symm
    change W (exprRangeComp31 e (U (f+g)) (V h)) =
      W (exprRangeComp31 e (U f) (V h)) + W (exprRangeComp31 e (U g) (V h))
    rw [map_add U, map_add, LinearMap.add_apply, map_add]
  map_smul' a f := by
    apply LinearMap.ext
    intro g
    let U := exprSmallEquiv31 L Acy B C p
    let V := exprSmallEquiv31 L Acy A B q
    let W := (exprSmallEquiv31 L Acy A C n).symm
    change W (exprRangeComp31 e (U (a • f)) (V g)) = a • W (exprRangeComp31 e (U f) (V g))
    rw [map_smul U,map_smul,LinearMap.smul_apply,map_smul]

theorem exprSmallComp_at31 (T : ExprTarget31 L Acy) {A B C : X} {p q n : ℤ} (e : p+q=n)
    (x : ExprSmallHom31 L Acy B C p) (y : ExprSmallHom31 L Acy A B q) :
    exprSmallRead31 T A C n (exprSmallComp31 e x y) =
      T.dg.m e (exprSmallRead31 T B C p x) (exprSmallRead31 T A B q y) := by
  let E := exprSmallEquiv31 L Acy A C n
  let Fx := exprSmallEquiv31 L Acy B C p x
  let Fy := exprSmallEquiv31 L Acy A B q y
  change exprRangeRead31 T A C n (E (E.symm (exprRangeComp31 e Fx Fy))) =
    T.dg.m e (exprRangeRead31 T B C p Fx) (exprRangeRead31 T A B q Fy)
  rw [E.apply_symm_apply]
  exact exprRangeComp_at31 T e Fx Fy

#print axioms exprSmallEquiv31
#print axioms exprSmallRead31
#print axioms exprSmall_ext31
#print axioms exprIntoSmall31
#print axioms exprIntoSmall_read31
#print axioms exprSmallD31
#print axioms exprSmallD_at31
#print axioms exprSmallComp31
#print axioms exprSmallComp_at31
end HigherReconstruction.PointRecovery.Morita.Table.DrinfeldWordExpr31
end
