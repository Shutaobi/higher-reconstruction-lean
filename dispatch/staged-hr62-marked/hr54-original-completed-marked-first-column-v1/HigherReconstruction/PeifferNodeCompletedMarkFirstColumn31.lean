import HigherReconstruction.PeifferNodeCompletedLiteralOverlap31
import HigherReconstruction.PeifferNodeCompletedBlowupFrame31

/-! First-column checks for multiplication by the original a and b.
They test exactly the marked source free generator and the positive
line frame, before assembling a 2x2 conjugacy or a scheme End map. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Cech
open TensorProduct
universe u

section Thin
variable (D A C B F : Type*) [CommRing D] [CommRing A] [CommRing C] [CommRing B] [CommRing F]
  [Algebra D A] [Algebra D C] [Algebra D B] [Algebra D F]
  [Algebra A B] [Algebra C B] [IsScalarTower D A B] [IsScalarTower D C B]
  (a : A) (c : C) (t : B)

private theorem nodeFirstLowerA31
    (ht : literalTensorNodeRestriction31 D A B F ((1 : F) ⊗ₜ[D] a) = (1 : F) ⊗ₜ[D] t)
    (recip : literalTensorNodeRestriction31 D A B F ((1 : F) ⊗ₜ[D] a) *
      literalTensorNodeRestriction31 D C B F ((1 : F) ⊗ₜ[D] c) = 1) :
    literalTensorNodeRestriction31 D A B F 1 =
      ((1 : F) ⊗ₜ[D] t) * literalTensorNodeRestriction31 D C B F ((1 : F) ⊗ₜ[D] c) := by
  rw [←ht, map_one, recip]

private theorem nodeFirstLowerB31
    (ht : literalTensorNodeRestriction31 D A B F ((1 : F) ⊗ₜ[D] a) = (1 : F) ⊗ₜ[D] t) :
    literalTensorNodeRestriction31 D A B F ((1 : F) ⊗ₜ[D] a) =
      ((1 : F) ⊗ₜ[D] t) * literalTensorNodeRestriction31 D C B F 1 := by
  rw [map_one, mul_one, ht]
end Thin

variable (k : Type u) [Field k]
attribute [local instance] literalNodeOriginalCompletionAlgebra31

theorem literalNodeCompletedFirstColumnFrameT31 :
    literalCompletedNodeResU31 k (literalCompletedNodeT31 k) =
      (1 : Formal k) ⊗ₜ[cone k] literalNodeRatioShift31 k 1 := rfl
theorem literalNodeCompletedFirstColumnFrameJ31 :
    literalCompletedNodeResW31 k (literalCompletedNodeJ31 k) =
      (1 : Formal k) ⊗ₜ[cone k] literalNodeRatioShift31 k (-1) := rfl

/-- The original first lower coordinate of a is 1 in U and J in W. -/
def literalNodeCompletedAFirstLower31 :=
  @nodeFirstLowerA31 ↥(cone k) ↥(chartU k) ↥(chartW k) (Laurent k) ↥(Formal k)
    (inferInstanceAs (CommRing ↥(cone k))) (inferInstanceAs (CommRing ↥(chartU k)))
    (inferInstanceAs (CommRing ↥(chartW k))) (inferInstanceAs (CommRing (Laurent k)))
    (inferInstanceAs (CommRing ↥(Formal k)))
    (literalNodeOriginalConeUAlgebra31 k) (literalNodeOriginalConeWAlgebra31 k)
    (literalNodeOriginalConeOverlapAlgebra31 k) (literalNodeOriginalCompletionAlgebra31 k)
    (literalNodeOverlapUAlgebra31 k) (literalNodeOverlapWAlgebra31 k)
    (literalNodeOriginalConeUTower31 k) (literalNodeOriginalConeWTower31 k)
    (literalNodeTInU31 k) (literalNodeJInW31 k) (literalNodeRatioShift31 k 1)
    (literalNodeCompletedFirstColumnFrameT31 k) (literalCompletedNodeOverlap_reciprocal31 k)

/-- The original first lower coordinate of b is T in U and 1 in W. -/
def literalNodeCompletedBFirstLower31 :=
  @nodeFirstLowerB31 ↥(cone k) ↥(chartU k) ↥(chartW k) (Laurent k) ↥(Formal k)
    (inferInstanceAs (CommRing ↥(cone k))) (inferInstanceAs (CommRing ↥(chartU k)))
    (inferInstanceAs (CommRing ↥(chartW k))) (inferInstanceAs (CommRing (Laurent k)))
    (inferInstanceAs (CommRing ↥(Formal k)))
    (literalNodeOriginalConeUAlgebra31 k) (literalNodeOriginalConeWAlgebra31 k)
    (literalNodeOriginalConeOverlapAlgebra31 k) (literalNodeOriginalCompletionAlgebra31 k)
    (literalNodeOverlapUAlgebra31 k) (literalNodeOverlapWAlgebra31 k)
    (literalNodeOriginalConeUTower31 k) (literalNodeOriginalConeWTower31 k)
    (literalNodeTInU31 k) (literalNodeRatioShift31 k 1) (literalNodeCompletedFirstColumnFrameT31 k)

#print axioms literalNodeCompletedFirstColumnFrameT31
#print axioms literalNodeCompletedFirstColumnFrameJ31
#print axioms literalNodeCompletedAFirstLower31
#print axioms literalNodeCompletedBFirstLower31
end HigherReconstruction.ResidueDual.Node.Cech
end
