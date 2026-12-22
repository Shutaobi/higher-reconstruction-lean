import HigherReconstruction.DiagonalBRTVExactDrinfeldFreeModel31

/-! Homogeneous expression syntax in the actual signed source table and
its marked epsilon symbols. No quotient target is assumed to exist. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.DrinfeldWordExpr31
open DiagonalTower (Cochain Chain)
open DiagonalWeights (twist)
universe u
variable {k : Type u} [Field k] {X : Type (u+1)}
variable {L : Table.{u,u+1,u+1} k X} {Acy : X → Prop}

inductive Expr31 (L : Table.{u,u+1,u+1} k X) (Acy : X → Prop) :
    X → X → ℤ → Type (u+1) where
  | source (A B : X) (n : ℤ) (f : (L.hom A B).X n) : Expr31 L Acy A B n
  | epsilon (A : X) (h : Acy A) : Expr31 L Acy A A (-1)
  | zero (A B : X) (n : ℤ) : Expr31 L Acy A B n
  | add {A B : X} {n : ℤ} (f g : Expr31 L Acy A B n) : Expr31 L Acy A B n
  | smul (a : k) {A B : X} {n : ℤ} (f : Expr31 L Acy A B n) : Expr31 L Acy A B n
  | comp {A B C : X} {p q n : ℤ} (e : p+q=n)
      (f : Expr31 L Acy B C p) (g : Expr31 L Acy A B q) : Expr31 L Acy A C n

def exprTwist31 (r : ℤ) {A B : X} {n : ℤ} (f : Expr31 L Acy A B n) : Expr31 L Acy A B n :=
  if r % 2 = 0 then f else Expr31.smul (-1) f

def exprD31 {A B : X} {n : ℤ} (f : Expr31 L Acy A B n) : Expr31 L Acy A B (n+1) := by
  induction f with
  | source A B n f => exact .source A B (n+1) ((L.hom A B).d n f)
  | epsilon A h => exact .source A A 0 (L.id A)
  | zero A B n => exact .zero A B (n+1)
  | add f g df dg => exact .add df dg
  | smul a f df => exact .smul a df
  | @comp A B C p q n e f g df dg =>
    exact .add (.comp (show p+1+q=n+1 by omega) df g)
      (exprTwist31 p (.comp (show p+(q+1)=n+1 by omega) f dg))

structure ExprTarget31 (L : Table.{u,u+1,u+1} k X) (Acy : X → Prop) : Type (u+2) where
  Obj : Type (u+1)
  dg : Table.{u,u+1,u+1} k Obj
  onObj : X → Obj
  ingress : StrictConeFunctor31 L dg onObj
  epsilon (A : X) (h : Acy A) : (dg.hom (onObj A) (onObj A)).X (-1)
  d_epsilon (A : X) (h : Acy A) : (dg.hom (onObj A) (onObj A)).d (-1) (epsilon A h) = dg.id (onObj A)

def exprEval31 (T : ExprTarget31 L Acy) {A B : X} {n : ℤ} (f : Expr31 L Acy A B n) :
    (T.dg.hom (T.onObj A) (T.onObj B)).X n := by
  induction f with
  | source A B n f => exact (T.ingress.map A B).app n f
  | epsilon A h => exact T.epsilon A h
  | zero A B n => exact 0
  | add f g ef eg => exact ef+eg
  | smul a f ef => exact a • ef
  | comp e f g ef eg => exact T.dg.m e ef eg

#print axioms Expr31
#print axioms exprD31
#print axioms ExprTarget31
#print axioms exprEval31
end HigherReconstruction.PointRecovery.Morita.Table.DrinfeldWordExpr31
end
