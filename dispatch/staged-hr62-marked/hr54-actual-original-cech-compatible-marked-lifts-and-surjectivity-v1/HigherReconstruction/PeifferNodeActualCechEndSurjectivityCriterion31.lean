import HigherReconstruction.PeifferNodeActualCechMarkedMatrixLifts31
import HigherReconstruction.PeifferNodeOriginalEndSurjFromLifts31

/-! Once the genuine action on the original scalar/line kernel is a ring
homomorphism, its readback on the displayed actual lift pairs already
forces surjectivity. The theorem does not posit a global comparison. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Cech
universe u

attribute [local instance] Reflection.ownAlgebra

variable (k : Type u) [Field k] [NeZero (2 : k)]

theorem literalCompletedNodeCechEndAction_surjective31
    (f : ↥(literalCompletedNodeCechCompatibleMatrixRing31 k) →+* (reflection k).E)
    (hs : ∀ s : Formal k, f (literalCompletedNodeCechScalarLift31 k s) = (reflection k).j s.val)
    (hm : ∀ g, f (literalCompletedNodeCechMarkedLift31 k g) = literalNodeOriginalMarkedOp31 k g) :
    Function.Surjective f :=
  originalReflectionEnd_surjective_of_generatorLift31 (reflection k) (axes k) f
    (literalCompletedNodeCechScalarLift31 k)
    (literalCompletedNodeCechMarkedLift31 k .z)
    (literalCompletedNodeCechMarkedLift31 k .a)
    (literalCompletedNodeCechMarkedLift31 k .b)
    hs (hm .z) (hm .a) (hm .b)

#print axioms literalCompletedNodeCechEndAction_surjective31
end HigherReconstruction.ResidueDual.Node.Cech
end
