import HigherReconstruction.DiagonalBRTVLiteralCOSRawCobarConvolutionCalculus21
import HigherReconstruction.DiagonalBRTVLiteralCOSRawCobarBarParitySigns21

/-! Differentiate the actual signed two-block tensor map, then
precompose with the original deconcatenation. This is the dS
expansion only; no coderivation or three-cut substitution is needed. -/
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
local notation "s₀" => (rawCobSplitOperator21 k J)
local notation "B₀" => (insertionBar (susp J) m)
local notation "d₀" => (rawCobDifferential21 m)
local notation "C₀" => rawCobConvolutionProduct21 (k:=k) (J:=J)

theorem rawCobSignedTwoBlock_d_expand21 :
    (d₀).comp (rawCobSignedTwoBlock21 k J) =
      (C₀ (((j₀).comp B₀).comp ε₀) j₀ - C₀ ((s₀).comp ε₀) j₀) +
        -(C₀ j₀ ((j₀).comp B₀) - C₀ j₀ s₀) := by
  have h₀ : ((d₀).comp j₀).comp ε₀ = ((j₀).comp B₀).comp ε₀ - (s₀).comp ε₀ := by
    rw [rawCobDifferential_oneBlockLinear21 m,LinearMap.sub_comp]
  have h : (d₀).comp ((j₀).comp ε₀) = ((j₀).comp B₀).comp ε₀ - (s₀).comp ε₀ :=
    (LinearMap.comp_assoc d₀ j₀ ε₀).symm.trans h₀
  change (d₀).comp (C₀ ((j₀).comp ε₀) j₀) = _
  rw [rawCobConvolutionProduct_differential21 m ((j₀).comp ε₀) j₀,h,
    rawCobBlock_shiftParity21,rawCobDifferential_oneBlockLinear21 m,
    rawCobConvolutionProduct_sub_left21,rawCobConvolutionProduct_neg_left21,
    rawCobConvolutionProduct_sub_right21]

theorem rawCobDifferential_split_expand21 :
    (d₀).comp s₀ =
      ((C₀ (((j₀).comp B₀).comp ε₀) j₀ - C₀ ((s₀).comp ε₀) j₀) +
        -(C₀ j₀ ((j₀).comp B₀) - C₀ j₀ s₀)).comp Δ₀ := by
  calc
    _ = ((d₀).comp (rawCobSignedTwoBlock21 k J)).comp Δ₀ :=
      (LinearMap.comp_assoc d₀ (rawCobSignedTwoBlock21 k J) Δ₀).symm
    _ = _ := congrArg (fun F : (WordV ⊗[k] WordV) →ₗ[k] BlockV => F.comp Δ₀)
      (rawCobSignedTwoBlock_d_expand21 m)

#print axioms rawCobSignedTwoBlock_d_expand21
#print axioms rawCobDifferential_split_expand21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
