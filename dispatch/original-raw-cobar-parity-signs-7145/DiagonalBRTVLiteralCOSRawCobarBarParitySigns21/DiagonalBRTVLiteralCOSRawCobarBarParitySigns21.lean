import HigherReconstruction.DiagonalBRTVLiteralCOSRawCobarOneBlockDifferential21
import HigherReconstruction.DiagonalBRTVLiteralCOSRawCobarSplitParity21
import HigherReconstruction.DiagonalBRTVLiteralCOSSourceInsertionWeight21

/-! The precise signs needed to expand the differential of the tensor
split. These identities are on the actual bar Words, with their old
parity, and compare to the original raw one-block reader. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {J : ℤ → Type}

theorem rawCobWordParity_involution21 :
    (BarCoderivation.parity (susp J)).comp (BarCoderivation.parity (susp J)) =
      (LinearMap.id : Words k (Sigma J) →ₗ[k] Words k (Sigma J)) := by
  apply rawCobWords_linear_ext21
  intro w
  change BarCoderivation.parity (susp J) (BarCoderivation.parity (susp J) (word w)) = word w
  rw [parity_word,map_smul,parity_word,BarDesuspension.sign_smul_involutive]

theorem rawCobInsertion_parityAnti21 {m : Ops k (Sigma J)}
    (hm : ContactDescent.Small.Minimal (susp J) m) :
    (insertionBar (susp J) m).comp (BarCoderivation.parity (susp J)) =
      -((BarCoderivation.parity (susp J)).comp (insertionBar (susp J) m)) := by
  apply rawCobWords_linear_ext21
  intro w
  change insertionBar (susp J) m (BarCoderivation.parity (susp J) (word w)) =
    -BarCoderivation.parity (susp J) (insertionBar (susp J) m (word w))
  have h := parity_grade (cosOriginalInsertion_grade21 hm w)
  rw [parity_word,map_smul,h,← BarDesuspension.neg_sign (k:=k) (degree (susp J) w),neg_smul,neg_neg]

theorem rawCobBlock_shiftParity21 :
    (rawCobParity21 k J).toLinearMap.comp
      ((bareCobOneBlockLinear21 k).comp (BarCoderivation.parity (susp J))) =
        -(bareCobOneBlockLinear21 k) := by
  apply rawCobWords_linear_ext21
  intro w
  change rawCobParity21 k J (bareCobOneBlockLinear21 k (BarCoderivation.parity (susp J) (word w))) =
    -bareCobOneBlockLinear21 k (word w)
  rw [parity_word,map_smul,map_smul,bareCobOneBlockLinear_word21,rawCobParity_bareOneBlock21,
    ← BarDesuspension.neg_sign (k:=k) (degree (susp J) w),neg_smul,smul_neg,
    BarDesuspension.sign_smul_involutive]

#print axioms rawCobWordParity_involution21
#print axioms rawCobInsertion_parityAnti21
#print axioms rawCobBlock_shiftParity21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
