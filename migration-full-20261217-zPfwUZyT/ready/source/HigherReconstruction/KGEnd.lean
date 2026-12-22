import HigherReconstruction.KGRoute
import HigherReconstruction.DiagonalPeriodTable
import HigherReconstruction.HHPeriodEnd

/-! The target sheet is exactly the inclusion of homogeneous endomorphisms in the chosen enhancement. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Assemble
open DiagonalTower DiagonalWeights DiagonalDGA HHPrimitive HHBarMap HHBarMap.DGSide BarCoderivation
open scoped DirectSum
universe u v
set_option maxHeartbeats 1000000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 130000
variable {k : Type u} [Field k] (A : DiagonalDGA.Algebra.{u,u} k) {i j l n : ℤ}

attribute [local instance] ring alg

variable {A} {B : DiagonalDGA.Algebra.{u,u} k} {P Q : COS.AlgebraDG k}

open Periodic
variable (Y : Cat.World.{u,v} k) (y : Y.O)

def evaluated : Sheet (Y.enhancement.dg.atLabel y) (Y.B.endDG y) where
  a i := (Y.B.chain.raw.space k y y i).subtype
  grade _ x := x.property
  one := rfl
  prod _ _ _ := rfl
  chain _ _ := rfl

theorem evaluated_test : (evaluated Y y).Test := by
  apply (evaluated Y y).test_of_coords
  · intro i x z h
    exact Subtype.ext h
  · intro i z h
    exact ⟨⟨z,h⟩,rfl⟩

theorem atObject {C : Morita.Category.{u,u,v} k} {x : C.Obj}
    (r : Route C Y.enhancement) (h : r.carries x y)
    (s : Sheet (C.dg.atLabel x) P) (hs : s.Test) :
    Nonempty (COS.Zigzag P (Y.B.endDG y)) :=
  identified r h s (evaluated Y y) hs (evaluated_test Y y)

#print axioms evaluated
#print axioms evaluated_test
#print axioms atObject

end HigherReconstruction.PointRecovery.Morita.Assemble
