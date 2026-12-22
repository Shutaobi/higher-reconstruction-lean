import HigherReconstruction.PeifferNodeCompletedLiteralOverlap31
import HigherReconstruction.PeifferNodeCompletedBlowupFrame31

/-! The difference on an actual pure tensor in the two completed
chart rings agrees with the frozen completed Čech map on that atom.
No product-base-change equivalence or scheme identification is used here. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Cech
open TensorProduct
universe u

private theorem tensorNodeChartDiffAtom31
    (D A C B F : Type*) [CommRing D] [CommRing A] [CommRing C] [CommRing B] [CommRing F]
    [Algebra D A] [Algebra D C] [Algebra D B] [Algebra D F]
    [Algebra A B] [Algebra C B] [IsScalarTower D A B] [IsScalarTower D C B]
    (q : B) (a : F) (x : A) (y : C) :
    literalTensorNodeRestriction31 D A B F (a ⊗ₜ[D] x) -
      ((1 : F) ⊗ₜ[D] q) * literalTensorNodeRestriction31 D C B F (a ⊗ₜ[D] y) =
        a ⊗ₜ[D] (algebraMap A B x - q * algebraMap C B y) := by
  simp only [literalTensorNodeRestriction_tmul31, Algebra.TensorProduct.tmul_mul_tmul,
    one_mul, TensorProduct.tmul_sub]

variable (k : Type u) [Field k]

/-- The two actual completed restrictions read on a pure chart tensor,
with the original positive Čech convention resU - T^j resW. -/
def literalCompletedNodeChartDiffOnAtom31 (j : ℤ) :=
  @tensorNodeChartDiffAtom31 ↥(cone k) ↥(chartU k) ↥(chartW k) (Laurent k) ↥(Formal k)
    (inferInstanceAs (CommRing ↥(cone k))) (inferInstanceAs (CommRing ↥(chartU k)))
    (inferInstanceAs (CommRing ↥(chartW k))) (inferInstanceAs (CommRing (Laurent k)))
    (inferInstanceAs (CommRing ↥(Formal k)))
    (literalNodeOriginalConeUAlgebra31 k) (literalNodeOriginalConeWAlgebra31 k)
    (literalNodeOriginalConeOverlapAlgebra31 k) (literalNodeOriginalCompletionAlgebra31 k)
    (literalNodeOverlapUAlgebra31 k) (literalNodeOverlapWAlgebra31 k)
    (literalNodeOriginalConeUTower31 k) (literalNodeOriginalConeWTower31 k)
    (literalNodeRatioShift31 k j)

/-- Read the same original left atom as a chart element. -/
def literalNodeCechChartUAtom31 (x : UPart k) : chartU k :=
  ⟨x.val, (literalNodeUPart_is_chart31 k x.val).mp x.property⟩

/-- Read the same original untwisted right atom as a chart element. -/
def literalNodeCechChartWAtom31 (y : WPart k 0) : chartW k :=
  ⟨y.val, (literalNodeWPart_zero_is_chart31 k y.val).mp y.property⟩

/-- Compare the restrictions with the previously checked original
completed delta applied to the same framed atom; no new delta is assumed. -/
def literalCompletedNodeChartDiffReadsFrozenAtom31 (j : ℤ) (a : Formal k) (z : Pair k 0) :=
  (literalCompletedNodeChartDiffOnAtom31 k j a
    (literalNodeCechChartUAtom31 k z.1) (literalNodeCechChartWAtom31 k z.2)).trans
      (literalCompletedNodeFrame_eval31 k j a z).symm

#print axioms literalCompletedNodeChartDiffOnAtom31
#print axioms literalCompletedNodeChartDiffReadsFrozenAtom31
end HigherReconstruction.ResidueDual.Node.Cech
end
