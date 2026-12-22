import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarLengthLayer21
import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarBlockDifferentialLength21

/-! In the actual positive length layer, the normalized differential
of an original clean block is minus its original signed split sum.
The entire actual insertion list lies in the eliminated lower level. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked
variable {J : ℤ → Type}

def normalizedCobLengthTopBlockState21 (k : Type) [Field k] (u : Sigma J) (n : ℕ)
    (b : CleanBlock21 u) (h : b.val.val.length = n+1) :
    normalizedCobLengthAtMost21 k u (n+1) := by
  refine ⟨normalizedBlock21 (k:=k) u b.val,?_⟩
  have hb : projectedCobOneBlock21 (k:=k) u b.val.val = normalizedBlock21 (k:=k) u b.val :=
    projectedCobOneBlock_nonempty21 u b.val.val b.val.property
  rw [← hb]
  exact normalizedCobLengthAtMost_projectedBlock21 u b.val.val (le_of_eq h)

def normalizedCobLengthTopSplitState21 (k : Type) [Field k] (u : Sigma J) (n : ℕ)
    (b : CleanBlock21 u) (h : b.val.val.length = n+1) :
    normalizedCobLengthAtMost21 k u (n+1) :=
  ⟨((splits b.val.val).map (projectedCobSplitAt21 (k:=k) u)).sum,
    (normalizedCobLengthAtMost_mono21 (k:=k) u (le_of_eq h))
      (normalizedCobSplit_sumLengthCleanBlock21 u b)⟩

variable {k : Type} [Field k] (u : Sigma J) {m : Ops k (Sigma J)}

theorem normalizedCobLengthLayer_topBlockD21 (st : StrictMinimal (susp J) u m) (n : ℕ)
    (b : CleanBlock21 u) (h : b.val.val.length = n+1) :
    normalizedCobLengthLayerD21 u st n
      (normalizedCobLengthLayerMk21 k u n (normalizedCobLengthTopBlockState21 k u n b h)) =
    normalizedCobLengthLayerMk21 k u n (-(normalizedCobLengthTopSplitState21 k u n b h)) := by
  rw [normalizedCobLengthLayerD_mk21]
  apply normalizedCobLengthLayer_eq_of_sub_mem21
  change normalizedCobDifferential21 u st (normalizedBlock21 (k:=k) u b.val) -
    (-((splits b.val.val).map (projectedCobSplitAt21 (k:=k) u)).sum) ∈
      normalizedCobLengthAtMost21 k u n
  rw [normalizedCobDifferential_block21,projectedCobBlockDifferential_siteSums21,
    sub_neg_eq_add,sub_add_cancel]
  have he : b.val.val.length-1 = n := by omega
  simpa only [he] using normalizedCobInsertion_sumLengthLower21 u st.minimal b.val.val

#print axioms normalizedCobLengthLayer_topBlockD21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
