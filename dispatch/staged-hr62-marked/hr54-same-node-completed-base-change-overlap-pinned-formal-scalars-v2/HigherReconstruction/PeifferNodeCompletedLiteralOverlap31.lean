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

local instance literalNodeOriginalCompletionAlgebra31 : Algebra (cone k) (Formal k) :=
  (baseEval (reflection k) (formalS k)).toRingHom.toAlgebra
local instance literalNodeOriginalConeUAlgebra31 : Algebra (cone k) (chartU k) :=
  (Subalgebra.inclusion (show cone k ≤ chartU k from inf_le_left)).toRingHom.toAlgebra
local instance literalNodeOriginalConeWAlgebra31 : Algebra (cone k) (chartW k) :=
  (Subalgebra.inclusion (show cone k ≤ chartW k from inf_le_right)).toRingHom.toAlgebra
local instance : Algebra (chartU k) (Laurent k) := literalNodeOverlapUAlgebra31 k
local instance : Algebra (chartW k) (Laurent k) := literalNodeOverlapWAlgebra31 k
local instance literalNodeOriginalConeUTower31 : IsScalarTower (cone k) (chartU k) (Laurent k) :=
  .of_algebraMap_eq fun _ => rfl
local instance literalNodeOriginalConeWTower31 : IsScalarTower (cone k) (chartW k) (Laurent k) :=
  .of_algebraMap_eq fun _ => rfl

abbrev LiteralCompletedNodeU31 := (Formal k) ⊗[cone k] (chartU k)
abbrev LiteralCompletedNodeW31 := (Formal k) ⊗[cone k] (chartW k)
abbrev LiteralCompletedNodeOverlap31 := (Formal k) ⊗[cone k] (Laurent k)

scoped instance literalCompletedNodeUFormalAlgebra31 :
    Algebra (Formal k) (LiteralCompletedNodeU31 k) :=
  Algebra.TensorProduct.leftAlgebra (R := ↥(cone k)) (S := ↥(Formal k))
    (A := ↥(Formal k)) (B := ↥(chartU k))
scoped instance literalCompletedNodeWFormalAlgebra31 :
    Algebra (Formal k) (LiteralCompletedNodeW31 k) :=
  Algebra.TensorProduct.leftAlgebra (R := ↥(cone k)) (S := ↥(Formal k))
    (A := ↥(Formal k)) (B := ↥(chartW k))
scoped instance literalCompletedNodeOverlapFormalAlgebra31 :
    Algebra (Formal k) (LiteralCompletedNodeOverlap31 k) :=
  Algebra.TensorProduct.leftAlgebra (R := ↥(cone k)) (S := ↥(Formal k))
    (A := ↥(Formal k)) (B := Laurent k)

def literalCompletedNodeResU31 :=
  @literalTensorNodeRestriction31 ↥(cone k) ↥(chartU k) (Laurent k) ↥(Formal k)
    (inferInstanceAs (CommRing ↥(cone k))) (inferInstanceAs (CommRing ↥(chartU k)))
    (inferInstanceAs (CommRing (Laurent k))) (inferInstanceAs (CommRing ↥(Formal k)))
    (literalNodeOriginalConeUAlgebra31 k) (inferInstanceAs (Algebra ↥(cone k) (Laurent k)))
    (literalNodeOriginalCompletionAlgebra31 k) (literalNodeOverlapUAlgebra31 k)
    (literalNodeOriginalConeUTower31 k)

def literalCompletedNodeResW31 :=
  @literalTensorNodeRestriction31 ↥(cone k) ↥(chartW k) (Laurent k) ↥(Formal k)
    (inferInstanceAs (CommRing ↥(cone k))) (inferInstanceAs (CommRing ↥(chartW k)))
    (inferInstanceAs (CommRing (Laurent k))) (inferInstanceAs (CommRing ↥(Formal k)))
    (literalNodeOriginalConeWAlgebra31 k) (inferInstanceAs (Algebra ↥(cone k) (Laurent k)))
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

abbrev literalCompletedNodeOverlapUAlgebra31 :=
  (literalCompletedNodeResU31 k).toRingHom.toAlgebra

theorem literalCompletedNodeOverlap_awayU31 :
    letI : Algebra (LiteralCompletedNodeU31 k) (LiteralCompletedNodeOverlap31 k) :=
      literalCompletedNodeOverlapUAlgebra31 k
    IsLocalization.Away (literalCompletedNodeT31 k) (LiteralCompletedNodeOverlap31 k) :=
  @literalTensorNodeRestriction_away31 ↥(cone k) ↥(chartU k) (Laurent k) ↥(Formal k)
    (inferInstanceAs (CommRing ↥(cone k))) (inferInstanceAs (CommRing ↥(chartU k)))
    (inferInstanceAs (CommRing (Laurent k))) (inferInstanceAs (CommRing ↥(Formal k)))
    (literalNodeOriginalConeUAlgebra31 k) (inferInstanceAs (Algebra ↥(cone k) (Laurent k)))
    (literalNodeOriginalCompletionAlgebra31 k) (literalNodeOverlapUAlgebra31 k)
    (literalNodeOriginalConeUTower31 k)
    (literalNodeTInU31 k) (literalNodeOriginalOverlap_awayU31 k)

abbrev literalCompletedNodeOverlapWAlgebra31 :=
  (literalCompletedNodeResW31 k).toRingHom.toAlgebra

theorem literalCompletedNodeOverlap_awayW31 :
    letI : Algebra (LiteralCompletedNodeW31 k) (LiteralCompletedNodeOverlap31 k) :=
      literalCompletedNodeOverlapWAlgebra31 k
    IsLocalization.Away (literalCompletedNodeJ31 k) (LiteralCompletedNodeOverlap31 k) :=
  @literalTensorNodeRestriction_away31 ↥(cone k) ↥(chartW k) (Laurent k) ↥(Formal k)
    (inferInstanceAs (CommRing ↥(cone k))) (inferInstanceAs (CommRing ↥(chartW k)))
    (inferInstanceAs (CommRing (Laurent k))) (inferInstanceAs (CommRing ↥(Formal k)))
    (literalNodeOriginalConeWAlgebra31 k) (inferInstanceAs (Algebra ↥(cone k) (Laurent k)))
    (literalNodeOriginalCompletionAlgebra31 k) (literalNodeOverlapWAlgebra31 k)
    (literalNodeOriginalConeWTower31 k)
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
