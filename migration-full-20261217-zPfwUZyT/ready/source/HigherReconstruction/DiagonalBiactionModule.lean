import HigherReconstruction.DiagonalBiactionAssoc
import HigherReconstruction.DiagonalBiactionLeibniz

/-! # Bimodules as honest right modules over the smaller enveloping dg algebra -/
namespace HigherReconstruction.DiagonalOrdinary
noncomputable section
open DiagonalRight DiagonalTower DiagonalTensor DiagonalDGA DiagonalWeights
open FormalDiagonalHessian
open scoped Classical
universe u v w
variable {k : Type u} [Field k] {I : Type v} [Fintype I] {p q n t : ℤ}
namespace Biaction
variable {A : DiagonalDGA.Algebra.{u,max u v} k} {D : Cochain.{u,max u v} k} (M : Biaction A D)

variable {b : I → P k I} (α : Morphism (RingHom.id k) A (ordinaryAlgebra b))
    (hi : ∀ n, Function.Injective (α.f.app n))

def asModule : ModuleR (enveloped α hi).source where
  c _ := D
  act _ _ _ e := M.operation e
  unital _ _ v := M.operation_unit v
  assoc _ _ _ v g f := M.operation_assoc g f v
  leibniz _ _ v f := M.operation_leibniz f v

theorem pure_action (e : n+q=t) (i : Place q) (x : A.c.X i.p) (y : A.c.X i.q) (v : D.X n) :
    (M.asModule α hi).act (X := ()) (Y := ()) n q t e (pure A.c A.c i x y) v =
      twist (i.q*(n+i.p)) (M.left (show i.q+(n+i.p)=t by have := i.sum; omega)
        y (M.right rfl v x)) :=
  M.operation_pure e i x y v

#print axioms asModule
#print axioms pure_action
#check @pure_action
end Biaction
end
end HigherReconstruction.DiagonalOrdinary
