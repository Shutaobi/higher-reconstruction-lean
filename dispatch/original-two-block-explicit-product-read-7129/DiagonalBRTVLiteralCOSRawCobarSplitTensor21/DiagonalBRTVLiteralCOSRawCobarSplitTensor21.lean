import HigherReconstruction.DiagonalBRTVLiteralCOSSourceBlockDifferential21

/-! The original signed split summand, as a linear map from the actual
deconcatenation coalgebra. The left parity is the suspended word parity.
Both endpoint blocks are read by the old map that sends the empty block
to zero, not to the multiplicative unit. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped TensorProduct
variable {k : Type} [Field k] {J : ℤ → Type}

def rawCobConvolutionProduct21
    (F G : Words k (Sigma J) →ₗ[k] RawBlockAlgebra21 k J) :
    (Words k (Sigma J) ⊗[k] Words k (Sigma J)) →ₗ[k] RawBlockAlgebra21 k J :=
  (TensorProduct.lift (LinearMap.mul k (RawBlockAlgebra21 k J))).comp (TensorProduct.map F G)

theorem rawCobConvolutionProduct_tmul21
    (F G : Words k (Sigma J) →ₗ[k] RawBlockAlgebra21 k J) (x y : Words k (Sigma J)) :
    rawCobConvolutionProduct21 F G (x ⊗ₜ[k] y) = F x * G y := by
  simp only [rawCobConvolutionProduct21,LinearMap.comp_apply,TensorProduct.map_tmul,
    TensorProduct.lift.tmul]
  rfl

def rawCobSignedTwoBlock21 (k : Type) [Field k] (J : ℤ → Type) :
    (Words k (Sigma J) ⊗[k] Words k (Sigma J)) →ₗ[k] RawBlockAlgebra21 k J :=
  rawCobConvolutionProduct21
    ((bareCobOneBlockLinear21 k).comp (BarCoderivation.parity (susp J)))
    (bareCobOneBlockLinear21 k)

theorem rawCobSignedTwoBlock_tmul21 (x y : Words k (Sigma J)) :
    rawCobSignedTwoBlock21 k J (x ⊗ₜ[k] y) =
      bareCobOneBlockLinear21 k (BarCoderivation.parity (susp J) x) *
        bareCobOneBlockLinear21 k y :=
  rawCobConvolutionProduct_tmul21 _ _ x y

theorem rawCobSignedTwoBlock_onBasis21 (l r : List (Sigma J)) :
    rawCobSignedTwoBlock21 k J (word l ⊗ₜ[k] word r) = bareCobSplit21 k l r := by
  have e : degree (susp J) l + 1 - 1 = degree (susp J) l := by omega
  simp only [rawCobSignedTwoBlock_tmul21,parity_word,map_smul,bareCobOneBlockLinear_word21,
    smul_mul_assoc,bareCobSplit21,e]

def rawCobSplitOperator21 (k : Type) [Field k] (J : ℤ → Type) :
    Words k (Sigma J) →ₗ[k] RawBlockAlgebra21 k J :=
  (rawCobSignedTwoBlock21 k J).comp deconcat

theorem rawCobSplitOperator_word21 (w : List (Sigma J)) :
    rawCobSplitOperator21 k J (word w) =
      ((splits w).map fun p => bareCobSplit21 k p.1 p.2).sum := by
  change rawCobSignedTwoBlock21 k J (deconcat (word w)) = _
  rw [deconcat_word,map_list_sum,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨l,r⟩ _
  exact rawCobSignedTwoBlock_onBasis21 (k:=k) l r

theorem bareCobBlockDifferential_tensorRead21 (m : Ops k (Sigma J)) (w : List (Sigma J)) :
    bareCobBlockDifferential21 m w =
      bareCobOneBlockLinear21 k (insertionBar (susp J) m (word w)) -
        rawCobSplitOperator21 k J (word w) := by
  rw [bareCobBlockDifferential21,rawCobSplitOperator_word21]

#print axioms rawCobConvolutionProduct_tmul21
#print axioms rawCobSignedTwoBlock_tmul21
#print axioms rawCobSignedTwoBlock_onBasis21
#print axioms rawCobSplitOperator_word21
#print axioms bareCobBlockDifferential_tensorRead21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
