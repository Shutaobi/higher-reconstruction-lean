import HigherReconstruction.DiagonalBRTVLiteralCOSRawCobarConvolutionCalculus21
import HigherReconstruction.DiagonalBRTVLiteralCOSRawCobarBarParitySigns21
import HigherReconstruction.DiagonalBRTVLiteralCOSRawCobarTripleSignedCancel21

/-! Expand dS + SB for the actual signed split S and actual insertion
B. The mixed terms use the existing marked coderivation identity,
while the double split terms cancel by the actual three-cut sum.
This is not a square-zero claim for the whole raw algebra. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped TensorProduct
variable {k : Type} [Field k] {J : ℤ → Type} (m : Ops k (Sigma J))

local notation "WordV" => Words k (Sigma J)
local notation "BlockV" => RawBlockAlgebra21 k J
local notation "j₀" => (bareCobOneBlockLinear21 k : WordV →ₗ[k] BlockV)
local notation "ε₀" => (BarCoderivation.parity (susp J) : WordV →ₗ[k] WordV)
local notation "s₀" => (rawCobSplitOperator21 k J)
local notation "Δ₀" => (deconcat : WordV →ₗ[k] (WordV ⊗[k] WordV))
local notation "B₀" => (insertionBar (susp J) m)
local notation "d₀" => (rawCobDifferential21 m)
local notation "Conv₀" => rawCobConvolutionProduct21 (k:=k) (J:=J)

theorem rawCobDifferential_split_expand21 :
    (d₀).comp s₀ =
      ((Conv₀ (((j₀).comp B₀).comp ε₀) j₀ -
        Conv₀ ((s₀).comp ε₀) j₀) +
        -(Conv₀ j₀ ((j₀).comp B₀) - Conv₀ j₀ s₀)).comp Δ₀ := by
  have h : (d₀).comp ((j₀).comp ε₀) = ((j₀).comp B₀).comp ε₀ - (s₀).comp ε₀ := by
    rw [← LinearMap.comp_assoc,rawCobDifferential_oneBlockLinear21,LinearMap.sub_comp]
  change (d₀).comp ((Conv₀ ((j₀).comp ε₀) j₀).comp Δ₀) = _
  rw [← LinearMap.comp_assoc,rawCobConvolutionProduct_differential21,h,
    rawCobBlock_shiftParity21,rawCobDifferential_oneBlockLinear21,
    rawCobConvolutionProduct_sub_left21,rawCobConvolutionProduct_neg_left21,
    rawCobConvolutionProduct_sub_right21]

theorem rawCobSplit_comp_insertion_expand21
    (hm : ContactDescent.Small.Minimal (susp J) m) :
    (s₀).comp B₀ = (-(Conv₀ (((j₀).comp B₀).comp ε₀) j₀) +
      Conv₀ j₀ ((j₀).comp B₀)).comp Δ₀ := by
  have hco : (Δ₀).comp B₀ =
      (TensorProduct.map B₀ (LinearMap.id : WordV →ₗ[k] WordV) +
        TensorProduct.map ε₀ B₀).comp Δ₀ :=
    BarMarked.insertion_odd (susp J) m
  have h₁ : ((j₀).comp ε₀).comp B₀ = -(((j₀).comp B₀).comp ε₀) := by
    have e : (ε₀).comp B₀ = -((B₀).comp ε₀) := by
      rw [rawCobInsertion_parityAnti21 hm,neg_neg]
    rw [LinearMap.comp_assoc,e,LinearMap.comp_neg,← LinearMap.comp_assoc]
  have h₂ : ((j₀).comp ε₀).comp ε₀ = j₀ := by
    rw [LinearMap.comp_assoc,rawCobWordParity_involution21,LinearMap.comp_id]
  change ((Conv₀ ((j₀).comp ε₀) j₀).comp Δ₀).comp B₀ = _
  rw [LinearMap.comp_assoc,hco,← LinearMap.comp_assoc,LinearMap.comp_add,
    rawCobConvolutionProduct_natural21,rawCobConvolutionProduct_natural21,
    h₁,h₂,LinearMap.comp_id,rawCobConvolutionProduct_neg_left21]

theorem rawCobDifferential_splitPlusInsert21
    (hm : ContactDescent.Small.Minimal (susp J) m) :
    (d₀).comp s₀ + (s₀).comp B₀ =
      (Conv₀ j₀ s₀ - Conv₀ ((s₀).comp ε₀) j₀).comp Δ₀ := by
  rw [rawCobDifferential_split_expand21 m,rawCobSplit_comp_insertion_expand21 m hm,
    ← LinearMap.add_comp]
  apply congrArg (fun F : (WordV ⊗[k] WordV) →ₗ[k] BlockV => F.comp Δ₀)
  abel

theorem rawCobDifferential_split_cancel21
    (hm : ContactDescent.Small.Minimal (susp J) m) :
    (d₀).comp s₀ + (s₀).comp B₀ = 0 := by
  apply rawCobWords_linear_ext21
  intro w
  have h := LinearMap.congr_fun (rawCobDifferential_splitPlusInsert21 m hm) (word w)
  change _ = Conv₀ j₀ s₀ (Δ₀ (word w)) -
    Conv₀ ((s₀).comp ε₀) j₀ (Δ₀ (word w)) at h
  exact h.trans (sub_eq_zero.mpr (rawCobSplitIteration_word21 (k:=k) w).symm)

#print axioms rawCobDifferential_split_expand21
#print axioms rawCobSplit_comp_insertion_expand21
#print axioms rawCobDifferential_splitPlusInsert21
#print axioms rawCobDifferential_split_cancel21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
