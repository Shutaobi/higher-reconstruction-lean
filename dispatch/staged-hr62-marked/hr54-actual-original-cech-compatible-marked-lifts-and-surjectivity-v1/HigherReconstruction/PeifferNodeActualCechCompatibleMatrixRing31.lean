import HigherReconstruction.PeifferNodeCompletedOriginalMarkedMatrices31
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Data.Matrix.Basic

/-! The compatible pairs of matrices on the two original completed
algebraic charts. This uses the exact existing restrictions and T frame;
it is not a sheaf or a construction of the Rees scheme. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Cech
universe u

private def nodeCechIntertwinerSubring31 {A B C : Type*} [Ring A] [Ring B] [Ring C]
    (f : A →+* C) (g : B →+* C) (d : C) : Subring (A × B) where
  carrier := {x | f x.1 * d = d * g x.2}
  zero_mem' := by
    change f 0 * d = d * g 0
    simp only [map_zero, zero_mul, mul_zero]
  one_mem' := by
    change f 1 * d = d * g 1
    simp only [map_one, one_mul, mul_one]
  add_mem' := by
    intro x y hx hy
    change f x.1 * d = d * g x.2 at hx
    change f y.1 * d = d * g y.2 at hy
    change f (x.1+y.1) * d = d * g (x.2+y.2)
    simp only [map_add, add_mul, mul_add, hx, hy]
  neg_mem' := by
    intro x hx
    change f x.1 * d = d * g x.2 at hx
    change f (-x.1) * d = d * g (-x.2)
    simp only [map_neg, neg_mul, mul_neg, hx]
  mul_mem' := by
    intro x y hx hy
    change f x.1 * d = d * g x.2 at hx
    change f y.1 * d = d * g y.2 at hy
    change f (x.1*y.1) * d = d * g (x.2*y.2)
    calc
      _ = f x.1 * (f y.1 * d) := by rw [map_mul, mul_assoc]
      _ = f x.1 * (d * g y.2) := congrArg (fun z => f x.1 * z) hy
      _ = (f x.1 * d) * g y.2 := (mul_assoc _ _ _).symm
      _ = (d * g x.2) * g y.2 := congrArg (fun z => z * g y.2) hx
      _ = _ := by rw [map_mul, mul_assoc]

variable (k : Type u) [Field k]
attribute [local instance] literalNodeOriginalCompletionAlgebra31
  literalNodeOriginalConeUAlgebra31 literalNodeOriginalConeWAlgebra31

abbrev LiteralCompletedNodeCechMatrixU31 := Matrix (Fin 2) (Fin 2) (LiteralCompletedNodeU31 k)
abbrev LiteralCompletedNodeCechMatrixW31 := Matrix (Fin 2) (Fin 2) (LiteralCompletedNodeW31 k)

def literalCompletedNodeCechCompatibleMatrixRing31 :
    Subring (LiteralCompletedNodeCechMatrixU31 k × LiteralCompletedNodeCechMatrixW31 k) :=
  nodeCechIntertwinerSubring31
    ((literalCompletedNodeResU31 k).toRingHom.mapMatrix)
    ((literalCompletedNodeResW31 k).toRingHom.mapMatrix)
    (literalNodeCompletedMarkGauge31 k 1)

theorem literalCompletedNodeCechCompatibleMatrix_mem31
    (p : LiteralCompletedNodeCechMatrixU31 k × LiteralCompletedNodeCechMatrixW31 k) :
    p ∈ literalCompletedNodeCechCompatibleMatrixRing31 k ↔
      p.1.map (literalCompletedNodeResU31 k) * literalNodeCompletedMarkGauge31 k 1 =
        literalNodeCompletedMarkGauge31 k 1 * p.2.map (literalCompletedNodeResW31 k) :=
  Iff.rfl

#print axioms literalCompletedNodeCechCompatibleMatrix_mem31
end HigherReconstruction.ResidueDual.Node.Cech
end
