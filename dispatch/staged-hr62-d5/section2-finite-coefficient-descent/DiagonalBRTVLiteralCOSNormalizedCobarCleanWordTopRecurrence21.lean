import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarPureWordLeibnizRead21
import HigherReconstruction.DiagonalBRTVLiteralCOSSourceDifferentialSums21
import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarCleanWordDifferentialDegree21

/-! Read the recursive split expression inside the very same normalized
algebra. The residual of the actual differential has the literal
insertion sum at the head and the same signed residual on the tail. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked
variable {J : ℤ → Type}

def normalizedCobCleanWordSplitValue21 (k : Type) [Field k] (u : Sigma J) :
    List (CleanBlock21 u) → NormalizedBlockAlgebra21 k u
  | [] => 0
  | b::bs =>
    -(((splits b.val.val).map (projectedCobSplitAt21 (k:=k) u)).sum *
        normalizedCobCleanWord21 k u bs) +
      DiagonalWeights.twist (normalizedCobCleanBlockDegree21 b)
        (normalizedBlock21 (k:=k) u b.val * normalizedCobCleanWordSplitValue21 k u bs)

variable {k : Type} [Field k] (u : Sigma J) {m : Ops k (Sigma J)}

theorem normalizedCobCleanWordSplitValue_cons21 (b : CleanBlock21 u) (bs : List (CleanBlock21 u)) :
    normalizedCobCleanWordSplitValue21 k u (b::bs) =
      -(((splits b.val.val).map (projectedCobSplitAt21 (k:=k) u)).sum *
          normalizedCobCleanWord21 k u bs) +
        DiagonalWeights.twist (normalizedCobCleanBlockDegree21 b)
          (normalizedBlock21 (k:=k) u b.val * normalizedCobCleanWordSplitValue21 k u bs) := rfl

theorem normalizedCobCleanWordSplitResidual_nil21 (st : StrictMinimal (susp J) u m) :
    normalizedCobDifferential21 u st (normalizedCobCleanWord21 k u []) -
      normalizedCobCleanWordSplitValue21 k u [] = 0 := by
  change normalizedCobDifferential21 u st 1 - 0 = 0
  rw [normalizedCobDifferential_atOne21,sub_zero]

theorem normalizedCobCleanWordSplitResidual_cons21 (st : StrictMinimal (susp J) u m)
    (b : CleanBlock21 u) (bs : List (CleanBlock21 u)) :
    normalizedCobDifferential21 u st (normalizedCobCleanWord21 k u (b::bs)) -
      normalizedCobCleanWordSplitValue21 k u (b::bs) =
      ((insertionSites b.val.val).map (projectedCobInsertionAt21 u m)).sum *
          normalizedCobCleanWord21 k u bs +
        DiagonalWeights.twist (normalizedCobCleanBlockDegree21 b)
          (normalizedBlock21 (k:=k) u b.val *
            (normalizedCobDifferential21 u st (normalizedCobCleanWord21 k u bs) -
              normalizedCobCleanWordSplitValue21 k u bs)) := by
  rw [normalizedCobDifferential_cleanCons21,normalizedCobDifferential_block21,
    projectedCobBlockDifferential_siteSums21,normalizedCobCleanWordSplitValue_cons21,sub_mul,mul_sub]
  by_cases h : normalizedCobCleanBlockDegree21 b % 2 = 0
  · simp only [DiagonalWeights.twist,if_pos h]
    abel
  · simp only [DiagonalWeights.twist,if_neg h]
    abel

#print axioms normalizedCobCleanWordSplitValue_cons21
#print axioms normalizedCobCleanWordSplitResidual_nil21
#print axioms normalizedCobCleanWordSplitResidual_cons21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
