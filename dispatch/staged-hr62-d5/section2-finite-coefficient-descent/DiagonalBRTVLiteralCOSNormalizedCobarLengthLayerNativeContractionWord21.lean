import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarLengthLayerFirstSeparatorNative21
import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarSingletonLeadContraction21
import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarLongLeadContraction21
import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarCleanWordTopSupport21

/-! On an actual clean basis representative in a positive original
letter-length layer, the native induced d and the first
separator descended directly along the original q satisfy HD+DH=id. Both terms stay in the same F_(n+1)/F_n. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked
variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J) {m : Ops k (Sigma J)}

def normalizedCobLengthCleanWordRepNative21 (n : ℕ) (xs : List (CleanBlock21 u))
    (h : (xs.map fun b => b.val.val.length).sum = n+1) : normalizedCobLengthAtMost21 k u (n+1) :=
  ⟨normalizedCobCleanWord21 k u xs,normalizedCobLengthAtMost_cleanWord21 u xs (le_of_eq h)⟩

def normalizedCobLengthCleanTopRepNative21 (st : StrictMinimal (susp J) u m) (n : ℕ) (xs : List (CleanBlock21 u))
    (h : (xs.map fun b => b.val.val.length).sum = n+1) : normalizedCobLengthAtMost21 k u (n+1) :=
  ⟨normalizedCobCleanWordSplitValue21 k u xs,h ▸ normalizedCobCleanWordSplitValue_length21 u st xs⟩

theorem normalizedCobLengthLayerD_cleanWordMkNative21 (st : StrictMinimal (susp J) u m)
    (n : ℕ) (xs : List (CleanBlock21 u)) (h : (xs.map fun b => b.val.val.length).sum = n+1) :
    normalizedCobLengthLayerD21 u st n (normalizedCobLengthLayerMk21 k u n
      (normalizedCobLengthCleanWordRepNative21 u n xs h)) = normalizedCobLengthLayerMk21 k u n
        (normalizedCobLengthCleanTopRepNative21 u st n xs h) := by
  let x := normalizedCobLengthCleanWordRepNative21 (k:=k) u n xs h
  let t := normalizedCobLengthCleanTopRepNative21 u st n xs h
  have hsub : (normalizedCobLengthDOn21 u st (n+1) x).val-t.val ∈ normalizedCobLengthAtMost21 k u n := by
    have hh : (xs.map fun b => b.val.val.length).sum-1 = n := by omega
    have hr := normalizedCobCleanWordSplitResidual_lower21 u st xs
    rw [hh] at hr
    exact hr
  exact (normalizedCobLengthLayerD_mk21 u st n x).trans
    (normalizedCobLengthLayer_eq_of_sub_mem21 u n (normalizedCobLengthDOn21 u st (n+1) x) t hsub)

theorem normalizedCobLengthLayerNativeContraction_word21 (st : StrictMinimal (susp J) u m)
    (n : ℕ) (hn : 0<n) (xs : List (CleanBlock21 u)) (hx : (xs.map fun b => b.val.val.length).sum = n+1) :
    let q := normalizedCobLengthLayerMk21 k u n
    let d := normalizedCobLengthLayerD21 u st n
    let h := normalizedCobLengthLayerFirstSeparatorNative21 (k:=k) u n
    let x := q (normalizedCobLengthCleanWordRepNative21 u n xs hx)
    h (d x) + d (h x) = x := by
  cases xs with
  | nil =>
    have hh : (0:ℕ) = n+1 := hx
    omega
  | cons a ys =>
    let q := normalizedCobLengthLayerMk21 k u n
    let d := normalizedCobLengthLayerD21 u st n
    let h := normalizedCobLengthLayerFirstSeparatorNative21 (k:=k) u n
    let H := normalizedCobFirstSeparatorLengthOn21 (k:=k) u (n+1)
    let x := normalizedCobLengthCleanWordRepNative21 (k:=k) u n (a::ys) hx
    let t := normalizedCobLengthCleanTopRepNative21 u st n (a::ys) hx
    have hd : d (q x) = q t := normalizedCobLengthLayerD_cleanWordMkNative21 u st n (a::ys) hx
    change h (d (q x)) + d (h (q x)) = q x
    by_cases ha : a.val.val.length = 1
    · cases ys with
      | nil =>
        have hh : a.val.val.length = n+1 := by
          simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] using hx
        omega
      | cons b zs =>
        let c := normalizedCobMergeLeadingClean21 u a b
        let e : k := koszulSign k (normalizedCobCleanBlockDegree21 a)
        have hc : ((c::zs).map fun j => j.val.val.length).sum = n+1 :=
          (normalizedCobMergeLeadingClean_length21 u a b zs).trans hx
        let xc := normalizedCobLengthCleanWordRepNative21 (k:=k) u n (c::zs) hc
        let tc := normalizedCobLengthCleanTopRepNative21 u st n (c::zs) hc
        have hh : H x = e • xc :=
          Subtype.ext (normalizedCobFirstSeparatorOnQ_cut21 u a b ha zs)
        have hsum : H t + e • tc = x :=
          Subtype.ext (normalizedCobFirstSeparator_singletonLead_cancel21 u a b ha zs)
        have hdc : d (q xc) = q tc := normalizedCobLengthLayerD_cleanWordMkNative21 u st n (c::zs) hc
        calc
          _ = q (H t) + e • d (q xc) := by
            rw [hd,normalizedCobLengthLayerFirstSeparatorNative_mk21 u n t,
              normalizedCobLengthLayerFirstSeparatorNative_mk21 u n x,hh,map_smul q,map_smul d]
          _ = q (H t + e • tc) := by rw [hdc,map_add q,map_smul q]
          _ = _ := congrArg q hsum
    · have ha' : 1 < a.val.val.length := by
        have hap := normalizedCobCleanBlock_length_pos21 u a
        omega
      have hh : H x = 0 := Subtype.ext (normalizedCobFirstSeparatorOnQ_noFirst21 u a ha ys)
      have ht : H t = x := Subtype.ext (normalizedCobFirstSeparator_longLead_cancel21 u a ha' ys)
      rw [hd,normalizedCobLengthLayerFirstSeparatorNative_mk21 u n t,
        normalizedCobLengthLayerFirstSeparatorNative_mk21 u n x,hh,ht,map_zero q,map_zero d,add_zero]

#print axioms normalizedCobLengthLayerD_cleanWordMkNative21
#print axioms normalizedCobLengthLayerNativeContraction_word21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
