import HigherReconstruction.DiagonalBRTVDrinfeldWordExprSyntax31
import Mathlib.Logic.Small.Basic

/-! Simultaneous evaluation in all actual targets. Its homogeneous image
is a submodule of the product, and is small because it is the image of
the explicit homogeneous expression type. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.DrinfeldWordExpr31
open DiagonalTower (Cochain Chain)
open DiagonalWeights (twist)
universe u
variable {k : Type u} [Field k] {X : Type (u+1)}
variable {L : Table.{u,u+1,u+1} k X} {Acy : X → Prop}

abbrev ExprEvalFamily31 (L : Table.{u,u+1,u+1} k X) (Acy : X → Prop) (A B : X) (n : ℤ) :=
  ∀ T : ExprTarget31 L Acy, (T.dg.hom (T.onObj A) (T.onObj B)).X n

def exprRange31 (L : Table.{u,u+1,u+1} k X) (Acy : X → Prop) (A B : X) (n : ℤ) :
    Submodule k (ExprEvalFamily31 L Acy A B n) where
  carrier := Set.range (fun x : Expr31 L Acy A B n => fun T : ExprTarget31 L Acy => exprEval31 T x)
  zero_mem' := ⟨Expr31.zero A B n,rfl⟩
  add_mem' := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨Expr31.add x y,rfl⟩
  smul_mem' := by
    rintro a _ ⟨x,rfl⟩
    exact ⟨Expr31.smul a x,rfl⟩

def exprIntoRange31 {A B : X} {n : ℤ} (x : Expr31 L Acy A B n) : exprRange31 L Acy A B n :=
  ⟨(fun T => exprEval31 T x),⟨x,rfl⟩⟩

theorem exprIntoRange_surj31 (L : Table.{u,u+1,u+1} k X) (Acy : X → Prop)
    (A B : X) (n : ℤ) : Function.Surjective (exprIntoRange31 (L:=L) (Acy:=Acy) (A:=A) (B:=B) (n:=n)) := by
  rintro ⟨x,hex⟩
  obtain ⟨y,hy⟩ := hex
  exact ⟨y,Subtype.ext hy⟩

instance exprRangeSmall31 (L : Table.{u,u+1,u+1} k X) (Acy : X → Prop) (A B : X) (n : ℤ) :
    Small.{u+1} (exprRange31 L Acy A B n) :=
  small_of_surjective (exprIntoRange_surj31 L Acy A B n)

#print axioms exprRange31
#print axioms exprIntoRange31
#print axioms exprIntoRange_surj31
#print axioms exprRangeSmall31
end HigherReconstruction.PointRecovery.Morita.Table.DrinfeldWordExpr31
end
