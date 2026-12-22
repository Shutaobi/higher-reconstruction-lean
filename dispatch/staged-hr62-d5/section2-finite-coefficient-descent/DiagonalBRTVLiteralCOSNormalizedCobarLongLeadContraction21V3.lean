import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarFirstSeparatorOnQ21
import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarMergeLeadingFirstCut21
import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarCleanWordProperHead21

/-! The nonsingleton-head case of the actual first-separator identity.
The arbitrary old suffix term is killed, and in the complete original
proper split sum only the first cut can have a singleton initial block. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarCoderivation
variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J)

theorem normalizedCobCoordinates_single_fromOriginal21 (w : FreeMonoid (CleanBlock21 u)) (r : k) :
    (normalizedCobCleanWordCoordinates21 k u).symm (MonoidAlgebra.single w r) =
      r • normalizedCobCleanWord21 k u (FreeMonoid.toList w) := by
  let E := normalizedCobCleanWordCoordinates21 k u
  have h : E.symm (MonoidAlgebra.single w (1:k)) = normalizedCobCleanWord21 k u (FreeMonoid.toList w) := by
    apply E.injective
    rw [AlgEquiv.apply_symm_apply]
    exact (normalizedCobCleanWordCoordinates_word21 u (FreeMonoid.toList w)).symm
  calc
    _ = E.symm (r • MonoidAlgebra.single w (1:k)) := by
      rw [MonoidAlgebra.smul_single,smul_eq_mul,mul_one]
    _ = _ := by rw [map_smul,h]

theorem normalizedCobFirstSeparatorOnQ_noFirst21 (b : CleanBlock21 u) (hb : b.val.val.length ≠ 1)
    (xs : List (CleanBlock21 u)) :
    normalizedCobFirstSeparatorOnQ21 k u (normalizedCobCleanWord21 k u (b::xs)) = 0 := by
  let E := normalizedCobCleanWordCoordinates21 k u
  apply E.injective
  change E (E.symm (normalizedCobFirstSeparatorCoordinates21 k u
    (E (normalizedCobCleanWord21 k u (b::xs))))) = E 0
  rw [AlgEquiv.apply_symm_apply,map_zero,normalizedCobCleanWordCoordinates_word21]
  change normalizedCobFirstSeparatorCoordinates21 k u
    (Finsupp.single (FreeMonoid.ofList (b::xs)) (1:k)) = 0
  rw [normalizedCobFirstSeparatorCoordinates_single21,one_smul]
  change normalizedCobFirstSeparatorWord21 k u (b::xs) = 0
  cases xs with
  | nil => rfl
  | cons c xs => exact if_neg hb

private theorem firstSeparatorOnQ_longLeft21 (b : CleanBlock21 u) (hb : b.val.val.length ≠ 1)
    (y : NormalizedBlockAlgebra21 k u) :
    normalizedCobFirstSeparatorOnQ21 k u (normalizedBlock21 (k:=k) u b.val*y) = 0 := by
  let Q := NormalizedBlockAlgebra21 k u
  let E := normalizedCobCleanWordCoordinates21 k u
  let H := normalizedCobFirstSeparatorOnQ21 k u
  let z := normalizedBlock21 (k:=k) u b.val
  let L : Q →ₗ[k] Q := {
    toFun x := z*x
    map_add' x y := mul_add z x y
    map_smul' r x := by
      exact (show z * (r • x) = r • (z * x) from by rw [mul_smul_comm]) }
  have hz : H.comp (L.comp E.symm.toLinearEquiv.toLinearMap) = 0 := by
    apply Finsupp.lhom_ext
    intro w r
    change H (z * E.symm (MonoidAlgebra.single w r)) = 0
    rw [normalizedCobCoordinates_single_fromOriginal21 u w r,mul_smul_comm,map_smul]
    change r • H (normalizedCobCleanWord21 k u (b::FreeMonoid.toList w)) = 0
    rw [normalizedCobFirstSeparatorOnQ_noFirst21 u b hb,smul_zero]
  have hy := LinearMap.congr_fun hz (E y)
  change H (z * E.symm (E y)) = 0 at hy
  rwa [AlgEquiv.symm_apply_apply] at hy

private theorem sumOfFnZeroForFirst21 {X : Type} [AddCommMonoid X] (n : ℕ) :
    (List.ofFn (fun _ : Fin n => (0:X))).sum = 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.ofFn_succ,List.sum_cons,ih,zero_add]

private theorem sumOfFnFirstForFirst21 {X : Type} [AddCommMonoid X] (n : ℕ) (hn : 0<n) (x : X) :
    (List.ofFn (fun i : Fin n => if i.val=0 then x else 0)).sum = x := by
  cases n with
  | zero => omega
  | succ n =>
    let f : Fin (n+1) → X := fun i => if i.val=0 then x else 0
    have h0 : f 0 = x := by simp [f]
    have hs : (fun i : Fin n => f i.succ) = (fun _ => (0:X)) := by
      funext i
      simp [f]
    change (List.ofFn f).sum = x
    rw [List.ofFn_succ,List.sum_cons,h0,hs,sumOfFnZeroForFirst21,add_zero]

theorem normalizedCobFirstSeparator_longLead_cancel21 (b : CleanBlock21 u) (hb : 1 < b.val.val.length)
    (xs : List (CleanBlock21 u)) :
    normalizedCobFirstSeparatorOnQ21 k u (normalizedCobCleanWordSplitValue21 k u (b::xs)) =
      normalizedCobCleanWord21 k u (b::xs) := by
  let Q := NormalizedBlockAlgebra21 k u
  let H := normalizedCobFirstSeparatorOnQ21 k u
  let P := normalizedCobCleanWord21 k u
  let y := normalizedCobCleanWordSplitValue21 k u xs
  let z := normalizedBlock21 (k:=k) u b.val
  let d := normalizedCobCleanBlockDegree21 b
  let n := b.val.val.length-1
  let i0 := normalizedCobCleanFirstProperIndex21 u b hb
  let f : Fin n → Q := fun i =>
    koszulSign k (normalizedCobCleanBlockDegree21 (normalizedCobLocalCleanTake21 u b i)) •
      P (normalizedCobLocalCleanTake21 u b i :: normalizedCobLocalCleanDrop21 u b i :: xs)
  have hb' : b.val.val.length ≠ 1 := by omega
  have hz : H (z*y) = 0 := firstSeparatorOnQ_longLeft21 u b hb' y
  have hTail : H (DiagonalWeights.twist d (z*y)) = 0 := by
    by_cases h : d % 2 = 0
    · rw [DiagonalWeights.twist,if_pos h,hz]
    · rw [DiagonalWeights.twist,if_neg h,map_neg,hz,neg_zero]
  have hf (i : Fin n) : H (f i) = if i.val = 0 then P (b::xs) else 0 := by
    by_cases hi : i.val = 0
    · have hidx : i = i0 := Fin.ext hi
      rw [if_pos hi,hidx]
      let v := normalizedCobLocalCleanTake21 u b i0
      let r := normalizedCobLocalCleanDrop21 u b i0
      have hv : v.val.val.length = 1 := normalizedCobLocalCleanTake_length21 u b i0
      change H (koszulSign k (normalizedCobCleanBlockDegree21 v) • P (v::r::xs)) = _
      rw [map_smul,normalizedCobFirstSeparatorOnQ_cut21 u v r hv xs]
      exact (BarDesuspension.sign_smul_involutive (k:=k) (normalizedCobCleanBlockDegree21 v)
        (P (normalizedCobMergeLeadingClean21 u v r::xs))).trans
          (congrArg (fun c : CleanBlock21 u => P (c::xs)) (normalizedCobLocalCleanSplit_rejoin21 u b i0))
    · let v := normalizedCobLocalCleanTake21 u b i
      let r := normalizedCobLocalCleanDrop21 u b i
      have hl : v.val.val.length = i.val+1 := normalizedCobLocalCleanTake_length21 u b i
      have hv : v.val.val.length ≠ 1 := by omega
      rw [if_neg hi]
      change H (koszulSign k (normalizedCobCleanBlockDegree21 v) • P (v::r::xs)) = 0
      rw [map_smul,normalizedCobFirstSeparatorOnQ_noFirst21 u v hv,smul_zero]
  have hSum : H ((List.ofFn f).sum) = P (b::xs) := by
    rw [map_list_sum H,List.map_ofFn]
    have he := congrArg (fun g : Fin n → Q => (List.ofFn g).sum) (funext hf)
    exact he.trans (sumOfFnFirstForFirst21 n (by dsimp [n]; omega) (P (b::xs)))
  have hT : normalizedCobCleanWordSplitValue21 k u (b::xs) =
      (List.ofFn f).sum + DiagonalWeights.twist d (z*y) :=
    normalizedCobCleanWordSplitValue_properHead21 u b xs
  rw [hT,map_add,hTail,hSum,add_zero]

#print axioms normalizedCobCoordinates_single_fromOriginal21
#print axioms normalizedCobFirstSeparatorOnQ_noFirst21
#print axioms normalizedCobFirstSeparator_longLead_cancel21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
