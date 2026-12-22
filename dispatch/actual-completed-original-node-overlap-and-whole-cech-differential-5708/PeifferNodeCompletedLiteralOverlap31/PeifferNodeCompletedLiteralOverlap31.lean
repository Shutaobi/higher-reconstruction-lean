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

local instance : Algebra (cone k) (Formal k) :=
  (baseEval (reflection k) (formalS k)).toRingHom.toAlgebra
local instance : Algebra (cone k) (chartU k) :=
  (Subalgebra.inclusion (show cone k ≤ chartU k from inf_le_left)).toRingHom.toAlgebra
local instance : Algebra (cone k) (chartW k) :=
  (Subalgebra.inclusion (show cone k ≤ chartW k from inf_le_right)).toRingHom.toAlgebra
local instance : Algebra (chartU k) (Laurent k) := literalNodeOverlapUAlgebra31 k
local instance : Algebra (chartW k) (Laurent k) := literalNodeOverlapWAlgebra31 k
local instance : IsScalarTower (cone k) (chartU k) (Laurent k) :=
  .of_algebraMap_eq fun _ => rfl
local instance : IsScalarTower (cone k) (chartW k) (Laurent k) :=
  .of_algebraMap_eq fun _ => rfl

abbrev LiteralCompletedNodeU31 := (Formal k) ⊗[cone k] (chartU k)
abbrev LiteralCompletedNodeW31 := (Formal k) ⊗[cone k] (chartW k)
abbrev LiteralCompletedNodeOverlap31 := (Formal k) ⊗[cone k] (Laurent k)

def literalCompletedNodeResU31 : LiteralCompletedNodeU31 k →ₐ[Formal k]
    LiteralCompletedNodeOverlap31 k :=
  literalTensorNodeRestriction31 (cone k) (chartU k) (Laurent k) (Formal k)
def literalCompletedNodeResW31 : LiteralCompletedNodeW31 k →ₐ[Formal k]
    LiteralCompletedNodeOverlap31 k :=
  literalTensorNodeRestriction31 (cone k) (chartW k) (Laurent k) (Formal k)

theorem literalCompletedNodeResU_tmul31 (s : Formal k) (a : chartU k) :
    literalCompletedNodeResU31 k (s ⊗ₜ[cone k] a) = s ⊗ₜ[cone k] (a : Laurent k) := rfl
theorem literalCompletedNodeResW_tmul31 (s : Formal k) (a : chartW k) :
    literalCompletedNodeResW31 k (s ⊗ₜ[cone k] a) = s ⊗ₜ[cone k] (a : Laurent k) := rfl

def literalCompletedNodeT31 : LiteralCompletedNodeU31 k :=
  (1 : Formal k) ⊗ₜ[cone k] literalNodeTInU31 k
def literalCompletedNodeJ31 : LiteralCompletedNodeW31 k :=
  (1 : Formal k) ⊗ₜ[cone k] literalNodeJInW31 k

theorem literalCompletedNodeOverlap_awayU31 :
    letI := (literalCompletedNodeResU31 k).toRingHom.toAlgebra
    IsLocalization.Away (literalCompletedNodeT31 k) (LiteralCompletedNodeOverlap31 k) :=
  literalTensorNodeRestriction_away31 (cone k) (chartU k) (Laurent k) (Formal k)
    (literalNodeTInU31 k) (literalNodeOriginalOverlap_awayU31 k)

theorem literalCompletedNodeOverlap_awayW31 :
    letI := (literalCompletedNodeResW31 k).toRingHom.toAlgebra
    IsLocalization.Away (literalCompletedNodeJ31 k) (LiteralCompletedNodeOverlap31 k) :=
  literalTensorNodeRestriction_away31 (cone k) (chartW k) (Laurent k) (Formal k)
    (literalNodeJInW31 k) (literalNodeOriginalOverlap_awayW31 k)

theorem literalCompletedNodeOverlap_reciprocal31 :
    literalCompletedNodeResU31 k (literalCompletedNodeT31 k) *
      literalCompletedNodeResW31 k (literalCompletedNodeJ31 k) = 1 := by
  change ((1 : Formal k) ⊗ₜ[cone k] T k) *
      ((1 : Formal k) ⊗ₜ[cone k] J k) = (1 : LiteralCompletedNodeOverlap31 k)
  simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, TJ, Algebra.TensorProduct.one_def]

#print axioms literalCompletedNodeResU_tmul31
#print axioms literalCompletedNodeResW_tmul31
#print axioms literalCompletedNodeOverlap_awayU31
#print axioms literalCompletedNodeOverlap_awayW31
#print axioms literalCompletedNodeOverlap_reciprocal31
end HigherReconstruction.ResidueDual.Node.Cech
end
