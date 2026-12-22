import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarLeibniz21
import HigherReconstruction.DiagonalBRTVLiteralCOSSourceDifferentialSums21
import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarInsertionSiteLength21
import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarSplitPositionSum21

/-! The same normalized differential on one original clean block
never increases total letter length. Its literal insertion sum
lowers length, and the actual split reads retain their endpoints. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J) {m : Ops k (Sigma J)}

private theorem lengthListSum_mem21 (n : ℕ) (xs : List (NormalizedBlockAlgebra21 k u))
    (h : ∀ x ∈ xs, x ∈ normalizedCobLengthAtMost21 k u n) :
    xs.sum ∈ normalizedCobLengthAtMost21 k u n := by
  induction xs with
  | nil => exact (normalizedCobLengthAtMost21 k u n).zero_mem
  | cons x xs ih =>
    rw [List.sum_cons]
    exact (normalizedCobLengthAtMost21 k u n).add_mem
      (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem normalizedCobInsertion_sumLengthLower21 (hm : ContactDescent.Small.Minimal (susp J) m)
    (w : List (Sigma J)) :
    ((insertionSites w).map (projectedCobInsertionAt21 u m)).sum ∈
      normalizedCobLengthAtMost21 k u (w.length-1) := by
  apply lengthListSum_mem21
  intro x hx
  obtain ⟨⟨l,v,r⟩,hs,rfl⟩ := List.mem_map.mp hx
  exact normalizedCobInsertionSite_lengthLower21 u hm hs

private theorem cleanSplitProduct_length21 (b : CleanBlock21 u) (v z : List (Sigma J))
    (hb : v++z = b.val.val) :
    projectedCobOneBlock21 (k:=k) u v * projectedCobOneBlock21 (k:=k) u z ∈
      normalizedCobLengthAtMost21 k u b.val.val.length := by
  have h0 : projectedCobOneBlock21 (k:=k) u ([] : List (Sigma J)) = 0 := by
    rw [projectedCobOneBlock21,bareCobOneBlock21,dif_pos rfl,map_zero]
  by_cases hv : v = []
  · rw [hv,h0,zero_mul]
    exact Submodule.zero_mem _
  by_cases hz : z = []
  · rw [hz,h0,mul_zero]
    exact Submodule.zero_mem _
  have hvu : u ∉ v := by
    intro h
    apply b.property
    rw [← hb]
    exact List.mem_append.mpr (Or.inl h)
  have hzu : u ∉ z := by
    intro h
    apply b.property
    rw [← hb]
    exact List.mem_append.mpr (Or.inr h)
  let cv : CleanBlock21 u := ⟨⟨v,hv⟩,hvu⟩
  let cz : CleanBlock21 u := ⟨⟨z,hz⟩,hzu⟩
  have hLen := congrArg List.length hb
  rw [List.length_append] at hLen
  have hi : ([cv,cz].map fun t => t.val.val.length).sum ≤ b.val.val.length := by
    change v.length+(z.length+0) ≤ b.val.val.length
    exact le_of_eq ((congrArg (fun n : ℕ => v.length+n) (Nat.add_zero z.length)).trans hLen)
  have h := normalizedCobLengthAtMost_cleanWord21 (k:=k) u [cv,cz] hi
  change normalizedBlock21 (k:=k) u cv.val * (normalizedBlock21 (k:=k) u cz.val * 1) ∈
    normalizedCobLengthAtMost21 k u b.val.val.length at h
  rw [mul_one] at h
  rw [projectedCobOneBlock_nonempty21 u v hv,projectedCobOneBlock_nonempty21 u z hz]
  exact h

theorem normalizedCobSplit_sumLengthCleanBlock21 (b : CleanBlock21 u) :
    ((splits b.val.val).map (projectedCobSplitAt21 (k:=k) u)).sum ∈
      normalizedCobLengthAtMost21 k u b.val.val.length := by
  have hr : normalizedBlockMk21 (k:=k) u (rawCobSplitOperator21 k J (word b.val.val)) =
      ((splits b.val.val).map (projectedCobSplitAt21 (k:=k) u)).sum := by
    rw [rawCobSplitOperator_word21,map_list_sum,List.map_map]
    rfl
  rw [← hr,normalizedCobSplit_sumByPosition21]
  apply lengthListSum_mem21
  intro x hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  exact (normalizedCobLengthAtMost21 k u b.val.val.length).smul_mem _
    (cleanSplitProduct_length21 u b _ _ (List.take_append_drop i.val b.val.val))

theorem normalizedCobDifferential_lengthCleanBlock21 (st : StrictMinimal (susp J) u m)
    (b : CleanBlock21 u) :
    normalizedCobDifferential21 u st (normalizedBlock21 (k:=k) u b.val) ∈
      normalizedCobLengthAtMost21 k u b.val.val.length := by
  rw [normalizedCobDifferential_block21,projectedCobBlockDifferential_siteSums21]
  refine (normalizedCobLengthAtMost21 k u b.val.val.length).sub_mem ?_
    (normalizedCobSplit_sumLengthCleanBlock21 u b)
  have h := normalizedCobInsertion_sumLengthLower21 u st.minimal b.val.val
  apply (mem_normalizedCobLengthAtMost21 u _ _).mpr
  intro w hw
  exact ((mem_normalizedCobLengthAtMost21 u _ _).mp h w hw).trans (Nat.sub_le _ _)

#print axioms normalizedCobInsertion_sumLengthLower21
#print axioms normalizedCobSplit_sumLengthCleanBlock21
#print axioms normalizedCobDifferential_lengthCleanBlock21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
