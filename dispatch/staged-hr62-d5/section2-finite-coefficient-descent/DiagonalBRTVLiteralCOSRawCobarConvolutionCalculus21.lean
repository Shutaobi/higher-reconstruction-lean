import HigherReconstruction.DiagonalBRTVLiteralCOSRawCobarSplitTensor21
import HigherReconstruction.DiagonalBRTVLiteralCOSRawCobarDerivation21

/-! Naturality, signed multiplication, and the additive expansions on
the original tensor square of Words. These are linear-map equalities
checked on the actual pure tensors; no differential square is used. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped TensorProduct
variable {k : Type} [Field k] {J : ℤ → Type}

theorem rawCobConvolutionProduct_natural21
    (F G : Words k (Sigma J) →ₗ[k] RawBlockAlgebra21 k J)
    (P Q : Words k (Sigma J) →ₗ[k] Words k (Sigma J)) :
    (rawCobConvolutionProduct21 F G).comp (TensorProduct.map P Q) =
      rawCobConvolutionProduct21 (F.comp P) (G.comp Q) := by
  apply TensorProduct.ext'
  intro x y
  simp only [LinearMap.comp_apply,TensorProduct.map_tmul,rawCobConvolutionProduct_tmul21]

theorem rawCobConvolutionProduct_differential21 (m : Ops k (Sigma J))
    (F G : Words k (Sigma J) →ₗ[k] RawBlockAlgebra21 k J) :
    (rawCobDifferential21 m).comp (rawCobConvolutionProduct21 F G) =
      rawCobConvolutionProduct21 ((rawCobDifferential21 m).comp F) G +
      rawCobConvolutionProduct21 ((rawCobParity21 k J).toLinearMap.comp F)
        ((rawCobDifferential21 m).comp G) := by
  apply TensorProduct.ext'
  intro x y
  simp only [LinearMap.comp_apply,LinearMap.add_apply,rawCobConvolutionProduct_tmul21]
  exact rawCobDifferential_leibniz21 m (F x) (G y)

theorem rawCobConvolutionProduct_sub_left21
    (F G H : Words k (Sigma J) →ₗ[k] RawBlockAlgebra21 k J) :
    rawCobConvolutionProduct21 (F-G) H =
      rawCobConvolutionProduct21 F H - rawCobConvolutionProduct21 G H := by
  apply TensorProduct.ext'
  intro x y
  simp only [rawCobConvolutionProduct_tmul21,LinearMap.sub_apply,sub_mul]

theorem rawCobConvolutionProduct_sub_right21
    (F G H : Words k (Sigma J) →ₗ[k] RawBlockAlgebra21 k J) :
    rawCobConvolutionProduct21 F (G-H) =
      rawCobConvolutionProduct21 F G - rawCobConvolutionProduct21 F H := by
  apply TensorProduct.ext'
  intro x y
  simp only [rawCobConvolutionProduct_tmul21,LinearMap.sub_apply,mul_sub]

theorem rawCobConvolutionProduct_neg_left21
    (F G : Words k (Sigma J) →ₗ[k] RawBlockAlgebra21 k J) :
    rawCobConvolutionProduct21 (-F) G = -rawCobConvolutionProduct21 F G := by
  apply TensorProduct.ext'
  intro x y
  simp only [rawCobConvolutionProduct_tmul21,LinearMap.neg_apply,neg_mul]

#print axioms rawCobConvolutionProduct_natural21
#print axioms rawCobConvolutionProduct_differential21
#print axioms rawCobConvolutionProduct_sub_left21
#print axioms rawCobConvolutionProduct_sub_right21
#print axioms rawCobConvolutionProduct_neg_left21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
