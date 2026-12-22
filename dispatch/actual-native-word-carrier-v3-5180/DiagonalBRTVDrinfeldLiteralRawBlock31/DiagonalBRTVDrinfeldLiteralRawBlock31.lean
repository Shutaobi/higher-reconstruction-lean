import HigherReconstruction.DiagonalBRTVDrinfeldWordGenerated31
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Algebra.DirectSum.Module

/-! Literal graded Drinfeld word carrier (same native universes).
A one-step block is a direct sum over the marked intermediate object
and the exact tail degree, with the original head Hom tensored with
the shorter block. This defines graded modules only, not a second
dg quotient or an equality of the given quotient carriers. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.ExactDrinfeldFreeModel31
open scoped DirectSum TensorProduct
universe u
variable {k : Type u} [Field k] {X : Type (u+1)}

structure LiteralWordLinear31 (k : Type u) [Field k] where
  V : Type (u+1)
  [instAdd : AddCommGroup V]
  [instModule : Module k V]

attribute [instance] LiteralWordLinear31.instAdd LiteralWordLinear31.instModule

def literalWordLinearOf31 (V : Type (u+1)) [hV : AddCommGroup V] [hM : Module k V] :
    LiteralWordLinear31 k where
  V := V
  instAdd := hV
  instModule := hM

abbrev literalRawStepIdx31 (Acy : X → Prop) := {A : X // Acy A} × ℤ

def literalRawBlock31 (L : Table.{u,u+1,u+1} k X) (Acy : X → Prop) :
    ℕ → X → X → ℤ → LiteralWordLinear31 k
  | 0,A,B,q => literalWordLinearOf31 ((L.hom A B).X q)
  | n+1,A,B,q =>
    literalWordLinearOf31 (⨁ i : literalRawStepIdx31 Acy,
      (L.hom i.1.val B).X (q+1-i.2) ⊗[k] (literalRawBlock31 L Acy n A i.1.val i.2).V)

abbrev literalRawWord31 (L : Table.{u,u+1,u+1} k X) (Acy : X → Prop) (A B : X) (q : ℤ) :=
  ⨁ n : ℕ, (literalRawBlock31 L Acy n A B q).V

#print axioms LiteralWordLinear31
#print axioms literalRawBlock31
#print axioms literalRawWord31
end HigherReconstruction.PointRecovery.Morita.Table.ExactDrinfeldFreeModel31
end
