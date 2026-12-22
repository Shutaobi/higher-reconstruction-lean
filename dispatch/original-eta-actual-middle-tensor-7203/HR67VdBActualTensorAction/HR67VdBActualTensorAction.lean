import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Module.LinearMap.End

/-! A module over the actual split vertex algebra, induced by one of
the specified linear action representations. It uses that action
on the original vectors, not the separate native path alphabet. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

universe u
variable {k I X : Type u} [Field k] [AddCommGroup X] [Module k X]

def vdBSplitActionModule (A : (I → k) →ₐ[k] Module.End k X) :
    Module (I → k) X where
  smul s x := A s x
  one_smul x := congrArg (fun f : Module.End k X => f x) (map_one A)
  mul_smul s t x := congrArg (fun f : Module.End k X => f x) (map_mul A s t)
  smul_zero s := map_zero (A s)
  smul_add s x y := map_add (A s) x y
  add_smul s t x := congrArg (fun f : Module.End k X => f x) (map_add A s t)
  zero_smul x := congrArg (fun f : Module.End k X => f x) (map_zero A)

theorem vdBSplitActionModule_read (A : (I → k) →ₐ[k] Module.End k X) (s : I → k) (x : X) :
    letI := vdBSplitActionModule A
    s • x = A s x := rfl

def vdBMiddleEvalRing (k : Type u) [Field k] (j : I) : (I → k) →+* k where
  toFun s := s j
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def vdBMiddleEvalModule (k : Type u) [Field k] (j : I) : Module (I → k) k :=
  Module.compHom k (vdBMiddleEvalRing k j)

#print axioms vdBSplitActionModule_read
#print axioms vdBMiddleEvalModule
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
