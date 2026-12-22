import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarFirstSeparatorOnQ21
import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarMergeLeadingCutShift21
import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarCleanWordProperHead21

/-! The singleton-leading contraction identity for the actual clean
split part. The leading restoring term survives; the ordered shifted
terms and the arbitrary original suffix cancel in the same algebra. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarCoderivation
variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J)

private theorem nativeTwist_eq_signSmul21 (d : ℤ) (x : NormalizedBlockAlgebra21 k u) :
    DiagonalWeights.twist d x = koszulSign k d • x := by
  by_cases h : d % 2 = 0
  · simp only [DiagonalWeights.twist,koszulSign,if_pos h,one_smul]
  · simp only [DiagonalWeights.twist,koszulSign,if_neg h]
    exact ((neg_smul (1:k) x).trans
      (congrArg (fun z : NormalizedBlockAlgebra21 k u => -z) (one_smul k x))).symm

private theorem nativeMerge_sign21 (a b : CleanBlock21 u) :
    koszulSign k (normalizedCobCleanBlockDegree21 (normalizedCobMergeLeadingClean21 u a b)) =
      -(koszulSign k (normalizedCobCleanBlockDegree21 a) *
        koszulSign k (normalizedCobCleanBlockDegree21 b)) := by
  let c := normalizedCobMergeLeadingClean21 u a b
  have hd : normalizedCobCleanBlockDegree21 c + 1 =
      normalizedCobCleanBlockDegree21 a + normalizedCobCleanBlockDegree21 b := by
    simpa only [degree,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] using
      normalizedCobMergeLeadingClean_degree21 u a b []
  have hs : -koszulSign k (normalizedCobCleanBlockDegree21 c) =
      koszulSign k (normalizedCobCleanBlockDegree21 a) *
        koszulSign k (normalizedCobCleanBlockDegree21 b) := by
    rw [BarDesuspension.neg_sign,hd,BarMarked.koszulSign_add]
  exact (neg_neg _).symm.trans (congrArg (fun r : k => -r) hs)

theorem normalizedCobFirstSeparator_singletonLead_cancel21 (a b : CleanBlock21 u)
    (ha : a.val.val.length = 1) (xs : List (CleanBlock21 u)) :
    normalizedCobFirstSeparatorOnQ21 k u (normalizedCobCleanWordSplitValue21 k u (a::b::xs)) +
      koszulSign k (normalizedCobCleanBlockDegree21 a) • normalizedCobCleanWordSplitValue21 k u
        (normalizedCobMergeLeadingClean21 u a b::xs) =
      normalizedCobCleanWord21 k u (a::b::xs) := by
  let Q := NormalizedBlockAlgebra21 k u
  let P := normalizedCobCleanWord21 k u
  let T := normalizedCobCleanWordSplitValue21 k u
  let Z : CleanBlock21 u → Q := fun d => normalizedBlock21 (k:=k) u d.val
  let e : CleanBlock21 u → k := fun d => koszulSign k (normalizedCobCleanBlockDegree21 d)
  let c := normalizedCobMergeLeadingClean21 u a b
  let s := T xs
  let H := normalizedCobFirstSeparatorOnQ21 k u
  let L : Q →ₗ[k] Q := {
    toFun z := Z a * z
    map_add' x y := mul_add (Z a) x y
    map_smul' r x := by
      exact (show (Z a) * (r • x) = r • ((Z a) * x) from by rw [mul_smul_comm]) }
  let F := H.comp L
  let proper (d : CleanBlock21 u) (i : Fin (d.val.val.length-1)) : Q :=
    e (normalizedCobLocalCleanTake21 u d i) •
      P (normalizedCobLocalCleanTake21 u d i :: normalizedCobLocalCleanDrop21 u d i :: xs)
  let f := proper b
  let g := proper c
  let gt (j : Fin (b.val.val.length-1)) := g (normalizedCobMergeLeadingShiftCut21 u a b j)
  let first := normalizedCobMergeLeadingFirstCut21 u a b
  have hHead (d : CleanBlock21 u) :
      T (d::xs) = (List.ofFn (proper d)).sum + e d • (Z d * s) :=
    (normalizedCobCleanWordSplitValue_properHead21 u d xs).trans
      (congrArg (fun v : Q => (List.ofFn (proper d)).sum + v)
        (nativeTwist_eq_signSmul21 u (normalizedCobCleanBlockDegree21 d) (Z d * s)))
  have hA : T (a::b::xs) = e a • (Z a * T (b::xs)) :=
    (normalizedCobCleanWordSplitValue_singletonHead21 u a ha (b::xs)).trans
      (nativeTwist_eq_signSmul21 u (normalizedCobCleanBlockDegree21 a) (Z a * T (b::xs)))
  have hFirst : g first = e a • P (a::b::xs) := by
    change e (normalizedCobLocalCleanTake21 u c first) •
      P (normalizedCobLocalCleanTake21 u c first :: normalizedCobLocalCleanDrop21 u c first :: xs) = _
    rw [normalizedCobMergeLeadingFirstCut_take21 u a b ha,normalizedCobMergeLeadingFirstCut_drop21 u a b ha]
  have hRoster : List.ofFn g = g first :: List.ofFn gt :=
    normalizedCobMergeLeadingCuts_ofFn21 u a b ha g
  have hShift (j : Fin (b.val.val.length-1)) : gt j = -F (f j) := by
    let v := normalizedCobLocalCleanTake21 u b j
    let z := normalizedCobLocalCleanDrop21 u b j
    let d := normalizedCobMergeLeadingClean21 u a v
    let i := normalizedCobMergeLeadingShiftCut21 u a b j
    have hg : gt j = e d • P (d::z::xs) := by
      change e (normalizedCobLocalCleanTake21 u c i) •
        P (normalizedCobLocalCleanTake21 u c i :: normalizedCobLocalCleanDrop21 u c i :: xs) = _
      rw [normalizedCobMergeLeadingShiftCut_take21 u a b ha j,
        normalizedCobMergeLeadingShiftCut_drop21 u a b ha j]
    have hf : F (f j) = e v • (e a • P (d::z::xs)) := by
      change H (Z a * (e v • P (v::z::xs))) = _
      rw [mul_smul_comm,map_smul]
      exact congrArg (fun y : Q => e v • y) (normalizedCobFirstSeparatorOnQ_cut21 u a v ha (z::xs))
    have hsgn : e d = -(e a * e v) := nativeMerge_sign21 (k:=k) u a v
    rw [hg,hf,hsgn,smul_smul]
    exact (neg_smul (e a * e v) (P (d::z::xs))).trans
      (congrArg (fun q : k => -(q • P (d::z::xs))) (mul_comm (e a) (e v)))
  have hSum : (List.ofFn gt).sum = -F ((List.ofFn f).sum) := by
    let G : Q →ₗ[k] Q := -F
    have hList : List.ofFn gt = (List.ofFn f).map G := by
      rw [List.map_ofFn]
      exact congrArg (fun r : Fin (b.val.val.length-1) → Q => List.ofFn r) (funext hShift)
    exact (congrArg (fun ls : List Q => ls.sum) hList).trans (map_list_sum G (List.ofFn f)).symm
  have hTail : e c • (Z c * s) = -F (e b • (Z b * s)) := by
    have hf : F (e b • (Z b * s)) = e b • (e a • (Z c * s)) := by
      change H (Z a * (e b • (Z b * s))) = _
      rw [mul_smul_comm,map_smul]
      exact congrArg (fun y : Q => e b • y) (normalizedCobFirstSeparatorOnQ_leftPair21 u a b ha s)
    have hsgn : e c = -(e a * e b) := nativeMerge_sign21 (k:=k) u a b
    rw [hf,hsgn,smul_smul]
    exact (neg_smul (e a * e b) (Z c*s)).trans
      (congrArg (fun q : k => -(q • (Z c*s))) (mul_comm (e a) (e b)))
  have hB : T (b::xs) = (List.ofFn f).sum + e b • (Z b*s) := hHead b
  have hC : T (c::xs) = (List.ofFn g).sum + e c • (Z c*s) := hHead c
  have hwhole : T (c::xs) + F (T (b::xs)) = e a • P (a::b::xs) := by
    rw [hC,hB,hRoster,List.sum_cons,hFirst,hSum,hTail,map_add]
    abel
  have hh : H (T (a::b::xs)) = e a • F (T (b::xs)) :=
    (congrArg H hA).trans (map_smul H (e a) (Z a * T (b::xs)))
  change H (T (a::b::xs)) + e a • T (c::xs) = P (a::b::xs)
  calc
    _ = e a • (T (c::xs) + F (T (b::xs))) := by
      rw [hh,smul_add,add_comm (e a • F (T (b::xs))) (e a • T (c::xs))]
    _ = e a • (e a • P (a::b::xs)) := congrArg (fun z : Q => e a • z) hwhole
    _ = _ := BarDesuspension.sign_smul_involutive (normalizedCobCleanBlockDegree21 a) (P (a::b::xs))

#print axioms normalizedCobFirstSeparator_singletonLead_cancel21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
