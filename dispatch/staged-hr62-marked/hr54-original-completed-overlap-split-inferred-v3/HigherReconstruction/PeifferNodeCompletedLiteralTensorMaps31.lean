import HigherReconstruction.PeifferNodeAffineTensorAway31
import HigherReconstruction.PeifferNodeLiteralOverlapLocalization31
import HigherReconstruction.PeifferNodeCechFormal

/-! Exact affine overlap after completion of the original Peiffer node.
The base algebra is the one in the checked completed Čech complex;
both restrictions land in the same tensor product of the old Laurent ring. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Cech
open TensorProduct
universe u
variable (k : Type u) [Field k]

def literalNodeOriginalCompletionAlgebra31 : Algebra (cone k) (Formal k) :=
  (baseEval (reflection k) (formalS k)).toRingHom.toAlgebra
def literalNodeOriginalConeUAlgebra31 : Algebra (cone k) (chartU k) :=
  (Subalgebra.inclusion (show cone k ≤ chartU k from inf_le_left)).toRingHom.toAlgebra
def literalNodeOriginalConeWAlgebra31 : Algebra (cone k) (chartW k) :=
  (Subalgebra.inclusion (show cone k ≤ chartW k from inf_le_right)).toRingHom.toAlgebra
attribute [local instance] literalNodeOriginalCompletionAlgebra31
  literalNodeOriginalConeUAlgebra31 literalNodeOriginalConeWAlgebra31

local instance : Algebra (chartU k) (Laurent k) := literalNodeOverlapUAlgebra31 k
local instance : Algebra (chartW k) (Laurent k) := literalNodeOverlapWAlgebra31 k
def literalNodeOriginalConeUTower31 : IsScalarTower (cone k) (chartU k) (Laurent k) :=
  .of_algebraMap_eq fun _ => rfl
def literalNodeOriginalConeWTower31 : IsScalarTower (cone k) (chartW k) (Laurent k) :=
  .of_algebraMap_eq fun _ => rfl

attribute [local instance] literalNodeOriginalConeUTower31 literalNodeOriginalConeWTower31

abbrev literalNodeOriginalConeOverlapAlgebra31 :=
  inferInstanceAs (Algebra ↥(cone k) (Laurent k))

abbrev LiteralCompletedNodeU31 := (Formal k) ⊗[cone k] (chartU k)
abbrev LiteralCompletedNodeW31 := (Formal k) ⊗[cone k] (chartW k)
abbrev LiteralCompletedNodeOverlap31 := (Formal k) ⊗[cone k] (Laurent k)

def literalCompletedNodeResU31 :=
  @literalTensorNodeRestriction31 ↥(cone k) ↥(chartU k) (Laurent k) ↥(Formal k)
    (inferInstanceAs (CommRing ↥(cone k))) (inferInstanceAs (CommRing ↥(chartU k)))
    (inferInstanceAs (CommRing (Laurent k))) (inferInstanceAs (CommRing ↥(Formal k)))
    (literalNodeOriginalConeUAlgebra31 k) (literalNodeOriginalConeOverlapAlgebra31 k)
    (literalNodeOriginalCompletionAlgebra31 k) (literalNodeOverlapUAlgebra31 k)
    (literalNodeOriginalConeUTower31 k)

def literalCompletedNodeResW31 :=
  @literalTensorNodeRestriction31 ↥(cone k) ↥(chartW k) (Laurent k) ↥(Formal k)
    (inferInstanceAs (CommRing ↥(cone k))) (inferInstanceAs (CommRing ↥(chartW k)))
    (inferInstanceAs (CommRing (Laurent k))) (inferInstanceAs (CommRing ↥(Formal k)))
    (literalNodeOriginalConeWAlgebra31 k) (literalNodeOriginalConeOverlapAlgebra31 k)
    (literalNodeOriginalCompletionAlgebra31 k) (literalNodeOverlapWAlgebra31 k)
    (literalNodeOriginalConeWTower31 k)

theorem literalCompletedNodeResU_tmul31 (s : Formal k) (a : chartU k) :
    literalCompletedNodeResU31 k (s ⊗ₜ[cone k] a) = s ⊗ₜ[cone k] (a : Laurent k) := rfl
theorem literalCompletedNodeResW_tmul31 (s : Formal k) (a : chartW k) :
    literalCompletedNodeResW31 k (s ⊗ₜ[cone k] a) = s ⊗ₜ[cone k] (a : Laurent k) := rfl

def literalCompletedNodeT31 : LiteralCompletedNodeU31 k :=
  (1 : Formal k) ⊗ₜ[cone k] literalNodeTInU31 k
def literalCompletedNodeJ31 : LiteralCompletedNodeW31 k :=
  (1 : Formal k) ⊗ₜ[cone k] literalNodeJInW31 k

#print axioms literalCompletedNodeResU_tmul31
#print axioms literalCompletedNodeResW_tmul31
end HigherReconstruction.ResidueDual.Node.Cech
end
