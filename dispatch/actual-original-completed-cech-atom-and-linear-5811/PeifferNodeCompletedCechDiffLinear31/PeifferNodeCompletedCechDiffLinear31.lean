import HigherReconstruction.PeifferNodeCompletedLiteralOverlap31
import HigherReconstruction.PeifferNodeCompletedBlowupFrame31

/-! The genuine linear difference of the original completed chart
restrictions. Construct it once with the fixed tensor algebras, then
specialize with no competing Formal-algebra instance. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Cech
open TensorProduct
universe u

section TensorChart
variable (D A C B F : Type*) [CommRing D] [CommRing A] [CommRing C] [CommRing B] [CommRing F]
  [Algebra D A] [Algebra D C] [Algebra D B] [Algebra D F]
  [Algebra A B] [Algebra C B] [IsScalarTower D A B] [IsScalarTower D C B]

private def tensorNodeChartDifferenceLinear31 (q : B) :
    ((F ⊗[D] A) × (F ⊗[D] C)) →ₗ[F] (F ⊗[D] B) :=
  (literalTensorNodeRestriction31 D A B F).toLinearMap.comp
    (LinearMap.fst F (F ⊗[D] A) (F ⊗[D] C)) -
  (LinearMap.mulLeft F ((1 : F) ⊗ₜ[D] q)).comp
    ((literalTensorNodeRestriction31 D C B F).toLinearMap.comp
      (LinearMap.snd F (F ⊗[D] A) (F ⊗[D] C)))

private theorem tensorNodeChartDifferenceLinear_apply31 (q : B)
    (z : (F ⊗[D] A) × (F ⊗[D] C)) :
    tensorNodeChartDifferenceLinear31 D A C B F q z =
      literalTensorNodeRestriction31 D A B F z.1 -
        ((1 : F) ⊗ₜ[D] q) * literalTensorNodeRestriction31 D C B F z.2 := rfl
end TensorChart

variable (k : Type u) [Field k]

/-- The linear difference resU - T^j resW in the two original trivializations. -/
def literalCompletedNodeChartDifferenceLinear31 (j : ℤ) :=
  @tensorNodeChartDifferenceLinear31 ↥(cone k) ↥(chartU k) ↥(chartW k) (Laurent k) ↥(Formal k)
    (inferInstanceAs (CommRing ↥(cone k))) (inferInstanceAs (CommRing ↥(chartU k)))
    (inferInstanceAs (CommRing ↥(chartW k))) (inferInstanceAs (CommRing (Laurent k)))
    (inferInstanceAs (CommRing ↥(Formal k)))
    (literalNodeOriginalConeUAlgebra31 k) (literalNodeOriginalConeWAlgebra31 k)
    (literalNodeOriginalConeOverlapAlgebra31 k) (literalNodeOriginalCompletionAlgebra31 k)
    (literalNodeOverlapUAlgebra31 k) (literalNodeOverlapWAlgebra31 k)
    (literalNodeOriginalConeUTower31 k) (literalNodeOriginalConeWTower31 k)
    (literalNodeRatioShift31 k j)

def literalCompletedNodeChartDifferenceLinear_apply31 (j : ℤ) :=
  @tensorNodeChartDifferenceLinear_apply31 ↥(cone k) ↥(chartU k) ↥(chartW k) (Laurent k) ↥(Formal k)
    (inferInstanceAs (CommRing ↥(cone k))) (inferInstanceAs (CommRing ↥(chartU k)))
    (inferInstanceAs (CommRing ↥(chartW k))) (inferInstanceAs (CommRing (Laurent k)))
    (inferInstanceAs (CommRing ↥(Formal k)))
    (literalNodeOriginalConeUAlgebra31 k) (literalNodeOriginalConeWAlgebra31 k)
    (literalNodeOriginalConeOverlapAlgebra31 k) (literalNodeOriginalCompletionAlgebra31 k)
    (literalNodeOverlapUAlgebra31 k) (literalNodeOverlapWAlgebra31 k)
    (literalNodeOriginalConeUTower31 k) (literalNodeOriginalConeWTower31 k)
    (literalNodeRatioShift31 k j)

#print axioms literalCompletedNodeChartDifferenceLinear31
#print axioms literalCompletedNodeChartDifferenceLinear_apply31
end HigherReconstruction.ResidueDual.Node.Cech
end
