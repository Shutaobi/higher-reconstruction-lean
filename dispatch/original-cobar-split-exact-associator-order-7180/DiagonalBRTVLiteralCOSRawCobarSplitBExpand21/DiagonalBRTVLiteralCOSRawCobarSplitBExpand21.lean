import HigherReconstruction.DiagonalBRTVLiteralCOSRawCobarConvolutionCalculus21
import HigherReconstruction.DiagonalBRTVLiteralCOSRawCobarBarParitySigns21

/-! Read S B through the actual marked odd coderivation identity of
the original insertion B. The tensor substitution is separated from
the application of that identity to the original deconcatenation. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped TensorProduct
variable {k : Type} [Field k] {J : ℤ → Type} (m : Ops k (Sigma J))

local notation "WordV" => Words k (Sigma J)
local notation "BlockV" => RawBlockAlgebra21 k J
local notation "Δ₀" => (deconcat : WordV →ₗ[k] (WordV ⊗[k] WordV))
local notation "j₀" => (bareCobOneBlockLinear21 k : WordV →ₗ[k] BlockV)
local notation "ε₀" => (BarCoderivation.parity (susp J) : WordV →ₗ[k] WordV)
local notation "B₀" => (insertionBar (susp J) m)
local notation "C₀" => rawCobConvolutionProduct21 (k:=k) (J:=J)
local notation "M₀" =>
  (TensorProduct.map B₀ (LinearMap.id : WordV →ₗ[k] WordV) + TensorProduct.map ε₀ B₀)

theorem rawCobSignedTwoBlock_B_expand21 (hm : ContactDescent.Small.Minimal (susp J) m) :
    (rawCobSignedTwoBlock21 k J).comp M₀ =
      -(C₀ (((j₀).comp B₀).comp ε₀) j₀) + C₀ j₀ ((j₀).comp B₀) := by
  have h₁ : ((j₀).comp ε₀).comp B₀ = -(((j₀).comp B₀).comp ε₀) := by
    have e : (ε₀).comp B₀ = -((B₀).comp ε₀) := by
      rw [rawCobInsertion_parityAnti21 hm,neg_neg]
    rw [LinearMap.comp_assoc,e,LinearMap.comp_neg,← LinearMap.comp_assoc]
  have h₂ : ((j₀).comp ε₀).comp ε₀ = j₀ := by
    rw [LinearMap.comp_assoc,rawCobWordParity_involution21,LinearMap.comp_id]
  change (C₀ ((j₀).comp ε₀) j₀).comp M₀ = _
  rw [LinearMap.comp_add,
    rawCobConvolutionProduct_natural21 ((j₀).comp ε₀) j₀ B₀ LinearMap.id,
    rawCobConvolutionProduct_natural21 ((j₀).comp ε₀) j₀ ε₀ B₀,
    h₁,h₂,LinearMap.comp_id,rawCobConvolutionProduct_neg_left21]

theorem rawCobSplit_comp_insertion_expand21 (hm : ContactDescent.Small.Minimal (susp J) m) :
    (rawCobSplitOperator21 k J).comp B₀ =
      (-(C₀ (((j₀).comp B₀).comp ε₀) j₀) + C₀ j₀ ((j₀).comp B₀)).comp Δ₀ := by
  have co : (Δ₀).comp B₀ = (M₀).comp Δ₀ := BarMarked.insertion_odd (susp J) m
  calc
    _ = (rawCobSignedTwoBlock21 k J).comp ((Δ₀).comp B₀) :=
      LinearMap.comp_assoc B₀ Δ₀ (rawCobSignedTwoBlock21 k J)
    _ = (rawCobSignedTwoBlock21 k J).comp ((M₀).comp Δ₀) :=
      congrArg (fun F : WordV →ₗ[k] (WordV ⊗[k] WordV) =>
        (rawCobSignedTwoBlock21 k J).comp F) co
    _ = ((rawCobSignedTwoBlock21 k J).comp M₀).comp Δ₀ :=
      (LinearMap.comp_assoc Δ₀ M₀ (rawCobSignedTwoBlock21 k J)).symm
    _ = _ := congrArg (fun F : (WordV ⊗[k] WordV) →ₗ[k] BlockV => F.comp Δ₀)
      (rawCobSignedTwoBlock_B_expand21 m hm)

#print axioms rawCobSignedTwoBlock_B_expand21
#print axioms rawCobSplit_comp_insertion_expand21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
