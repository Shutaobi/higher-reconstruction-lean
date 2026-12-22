import HigherReconstruction.DiagonalBRTVLiteralCOSRawCobarSplitDExpand21
import HigherReconstruction.DiagonalBRTVLiteralCOSRawCobarSplitBExpand21
import HigherReconstruction.DiagonalBRTVLiteralCOSRawCobarTripleSignedCancel21

/-! Same dS + SB terminal, using the separately typed dS and SB
expansions. The middle terms cancel in the literal two-word tensor
Hom, and the remaining terms are the exact original triple cuts. -/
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

private theorem rawCobSplitMiddle_cancel21 {M : Type*} [AddCommGroup M] (a b c e : M) :
    ((a-b) + -(c-e)) + (-a+c) = e-b := by abel

theorem rawCobDifferential_splitPlusInsert21
    (hm : ContactDescent.Small.Minimal (susp J) m) :
    (d₀).comp s₀ + (s₀).comp B₀ =
      (C₀ j₀ s₀ - C₀ ((s₀).comp ε₀) j₀).comp Δ₀ := by
  rw [rawCobDifferential_split_expand21 m,rawCobSplit_comp_insertion_expand21 m hm,
    ← LinearMap.add_comp]
  exact congrArg (fun F : (WordV ⊗[k] WordV) →ₗ[k] BlockV => F.comp Δ₀)
    (rawCobSplitMiddle_cancel21 (C₀ (((j₀).comp B₀).comp ε₀) j₀) (C₀ ((s₀).comp ε₀) j₀)
      (C₀ j₀ ((j₀).comp B₀)) (C₀ j₀ s₀))

theorem rawCobDifferential_split_cancel21
    (hm : ContactDescent.Small.Minimal (susp J) m) :
    (d₀).comp s₀ + (s₀).comp B₀ = 0 := by
  apply rawCobWords_linear_ext21
  intro w
  have h := LinearMap.congr_fun (rawCobDifferential_splitPlusInsert21 m hm) (word w)
  change _ = C₀ j₀ s₀ (Δ₀ (word w)) - C₀ ((s₀).comp ε₀) j₀ (Δ₀ (word w)) at h
  exact h.trans (sub_eq_zero.mpr (rawCobSplitIteration_word21 (k:=k) w).symm)

#print axioms rawCobDifferential_splitPlusInsert21
#print axioms rawCobDifferential_split_cancel21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
