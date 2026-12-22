import HigherReconstruction.PeifferNodeCompletedLiteralTensorMaps31
import HigherReconstruction.PeifferNodeCompletedBlowupFrame31
import Mathlib.LinearAlgebra.TensorProduct.Prod

/-! Coordinate the actual completed pair of chart section modules.
This is just product distributivity on the fixed original tensor
base, separate from the differential and scheme statements. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Cech
open TensorProduct
universe u

section PairTensor
variable (D F Q A C : Type*) [CommRing D] [CommRing F] [Algebra D F]
  [AddCommGroup Q] [Module D Q] [AddCommGroup A] [Module D A] [AddCommGroup C] [Module D C]

private def tensorNodeChartPairEquiv31 (e : Q ≃ₗ[D] (A × C)) :
    (F ⊗[D] Q) ≃ₗ[F] ((F ⊗[D] A) × (F ⊗[D] C)) :=
  (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl F F) e).trans
    (TensorProduct.prodRight D F F A C)

private theorem tensorNodeChartPairEquiv_tmul31 (e : Q ≃ₗ[D] (A × C)) (a : F) (z : Q) :
    tensorNodeChartPairEquiv31 D F Q A C e (a ⊗ₜ[D] z) =
      (a ⊗ₜ[D] (e z).1, a ⊗ₜ[D] (e z).2) := by
  rcases h : e z with ⟨x,y⟩
  simp only [tensorNodeChartPairEquiv31, LinearEquiv.trans_apply,
    TensorProduct.AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply,
    h, TensorProduct.prodRight_tmul]
end PairTensor

variable (k : Type u) [Field k]
attribute [local instance] literalNodeOriginalConeUAlgebra31 literalNodeOriginalConeWAlgebra31

/-- The same original supports, now as elements of the actual
untwisted U and W rings. -/
def literalNodeUntwistedChartPair31 : Pair k 0 ≃ₗ[cone k] (chartU k : Type u) × (chartW k : Type u) where
  toFun x := (⟨x.1.val,x.1.property⟩,⟨x.2.val,x.2.property⟩)
  invFun x := (⟨x.1.val,x.1.property⟩,⟨x.2.val,x.2.property⟩)
  left_inv := by rintro ⟨⟨_,_⟩,⟨_,_⟩⟩; rfl
  right_inv := by rintro ⟨⟨_,_⟩,⟨_,_⟩⟩; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def literalCompletedNodeUntwistedChartPair31 :=
  @tensorNodeChartPairEquiv31 ↥(cone k) ↥(Formal k) (Pair k 0) ↥(chartU k) ↥(chartW k)
    (inferInstanceAs (CommRing ↥(cone k))) (inferInstanceAs (CommRing ↥(Formal k)))
    (literalNodeOriginalCompletionAlgebra31 k)
    (inferInstanceAs (AddCommGroup (Pair k 0))) (inferInstanceAs (Module ↥(cone k) (Pair k 0)))
    (inferInstanceAs (AddCommGroup ↥(chartU k))) (inferInstanceAs (Module ↥(cone k) ↥(chartU k)))
    (inferInstanceAs (AddCommGroup ↥(chartW k))) (inferInstanceAs (Module ↥(cone k) ↥(chartW k)))
    (literalNodeUntwistedChartPair31 k)

def literalCompletedNodeUntwistedChartPair_tmul31 :=
  @tensorNodeChartPairEquiv_tmul31 ↥(cone k) ↥(Formal k) (Pair k 0) ↥(chartU k) ↥(chartW k)
    (inferInstanceAs (CommRing ↥(cone k))) (inferInstanceAs (CommRing ↥(Formal k)))
    (literalNodeOriginalCompletionAlgebra31 k)
    (inferInstanceAs (AddCommGroup (Pair k 0))) (inferInstanceAs (Module ↥(cone k) (Pair k 0)))
    (inferInstanceAs (AddCommGroup ↥(chartU k))) (inferInstanceAs (Module ↥(cone k) ↥(chartU k)))
    (inferInstanceAs (AddCommGroup ↥(chartW k))) (inferInstanceAs (Module ↥(cone k) ↥(chartW k)))
    (literalNodeUntwistedChartPair31 k)

#print axioms literalNodeUntwistedChartPair31
#print axioms literalCompletedNodeUntwistedChartPair31
#print axioms literalCompletedNodeUntwistedChartPair_tmul31
end HigherReconstruction.ResidueDual.Node.Cech
end
