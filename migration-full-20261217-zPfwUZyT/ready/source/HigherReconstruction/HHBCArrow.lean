import HigherReconstruction.PeifferCYDelta
import HigherReconstruction.HHBarNormalGrading
import HigherReconstruction.HHBarResolutionLift
/-!
# The actual dg restriction on right modules

For a strict algebra map pull the action back without changing the
underlying complex. No hypothesis of projectivity after restriction
is involved in this construction.
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.NCCR.BCL
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone HigherReconstruction.HHPrimitive
open scoped TensorProduct
universe u
set_option maxHeartbeats 1700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
variable {k Λ A Q R B I S T X Y Z : Type u} [Field k]
  [Ring Λ] [Algebra k Λ] [Ring R] [Algebra k R] [Ring A] [Algebra k A]
  [Ring Q] [Algebra k Q]
  {M : Model k B R} {N : Model k I A} {D : DGSide M Λ} {P : DGSide N Q}
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [AddCommGroup Z] [Module k Z] [AddCommGroup S] [Module k S]
  [AddCommGroup T] [Module k T]

structure Arrow (D : DGSide M Λ) (P : DGSide N Q) extends
    DGSide.StrictDG D.weight D.dQ P.weight P.dQ where

namespace Arrow
variable (j : Arrow D P)

def right (V : RightAct k Q X) : RightAct k Λ X where
  act := V.act.comp j.alg.toLinearMap
  one x := by change V.act (j.alg 1) x = x; rw [map_one,V.one]
  mul a b x := by change V.act (j.alg (a*b)) x = _; rw [map_mul,V.mul]; rfl

def pull (V : Target P X) : Target D X where
  action := j.right V.action
  δ := V.δ
  weight := V.weight
  square := V.square
  δ_grade := V.δ_grade
  act_grade _ _ hx a := V.act_weight hx (j.grade (D.atom_weight a))
  leibniz i x hx a := by
    change V.δ (V.action.act (j.alg a) x) =
      V.action.act (j.alg a) (V.δ x) + koszulSign k i • V.action.act (j.alg (D.dQ a)) x
    rw [j.chain,V.leibniz i x hx]

theorem pull_acyclic {V : Target P X} (h : V.Acyclic) : (j.pull V).Acyclic := h

theorem pull_map {V : Target P X} {W : Target P Y} {p : ℤ}
    {f : X →ₗ[k] Y} (h : V.GrMap W p f) : (j.pull V).GrMap (j.pull W) p f :=
  ⟨fun x a => h.1 x (j.alg a),h.2⟩

end Arrow

def inflate (q : R →ₐ[k] A) (U : RightAct k A S) : RightAct k R S where
  act := U.act.comp q.toLinearMap
  one x := by change U.act (q 1) x = x; rw [map_one,U.one]
  mul a b x := by change U.act (q (a*b)) x = _; rw [map_mul,U.mul]; rfl

namespace Arrow
variable (j : Arrow D P)

def Over (q : R →ₐ[k] A) : Prop := ∀ a, P.π (j.alg a) = q (D.π a)

theorem pull_inflated {q : R →ₐ[k] A} (h : j.Over q) (U : RightAct k A S)
    (a : Λ) (x : S) :
    (j.pull (concentrated P U)).action.act a x =
      (concentrated D (inflate q U)).action.act a x := by
  change U.act (P.π (j.alg a)) x = U.act (q (D.π a)) x
  rw [h]

end Arrow

#print axioms Arrow.pull
#print axioms Arrow.pull_map
#print axioms Arrow.pull_inflated
end HigherReconstruction.PeifferBar.NCCR.BCL
end
