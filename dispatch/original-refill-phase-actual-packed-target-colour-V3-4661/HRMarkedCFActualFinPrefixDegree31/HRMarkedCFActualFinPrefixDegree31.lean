import HigherReconstruction.HRMarkedCFActualRankPrefixListSplit31

/-! The actual finite-index Leibniz prefix equals the ordered earlier
cluster entries. This reconciles the original derivative prefix sum
with the exact inside block order of the parent τ. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.OrderingSign
open scoped BigOperators Classical

def cfActualFinPrefixDegree31 {n : ℕ} (d : Fin n → ℤ) (j : Fin n) : ℤ :=
  ∑ i, if i<j then d i else 0

theorem cfActualFinPrefixDegree_take31 {n : ℕ} (d : Fin n → ℤ) (j : Fin n) :
    cfActualFinPrefixDegree31 d j = ((List.ofFn d).take j.val).sum := by
  let l := List.finRange n
  let k : Fin l.length := ⟨j.val,by rw [List.length_finRange]; exact j.isLt⟩
  have hj : l.get k=j := by
    apply Fin.ext
    change (l.get k).val=j.val
    simp only [l,List.get_eq_getElem,List.getElem_finRange,Fin.coe_cast]
    rfl
  have hsplit : l = l.take j.val++j::l.drop (j.val+1) :=
    (cfActualListPrefix_split31 l k).trans (by rw [hj])
  have hn : l.Nodup := List.nodup_finRange _
  have hU : l.toFinset = Finset.univ := by ext i; simp [l]
  have hs : l.Pairwise (fun a b => a.val<b.val) := by
    apply List.pairwise_iff_getElem.mpr
    intro i k hi hk hik
    simpa only [l,List.getElem_finRange,Fin.coe_cast] using hik
  have h := cfActualRankPrefix_of_split31 Fin.val d _ _ j
    (hsplit ▸ hs) (hsplit ▸ hn) (hsplit ▸ hU)
  have he : cfActualFinPrefixDegree31 d j = cfActualRankPrefix31 Fin.val d j := by
    unfold cfActualFinPrefixDegree31 cfActualRankPrefix31 cfActualRankPrefixBit31
    apply Finset.sum_congr rfl
    intro i _
    change (if i.val<j.val then d i else 0) = (if i.val<j.val then 1 else 0) * d i
    split <;> simp
  rw [he,h,List.map_take]
  change ((List.map d (List.ofFn (fun i : Fin n => i))).take j.val).sum = _
  have hf : (d ∘ (fun i : Fin n => i)) = d := rfl
  rw [List.map_ofFn,hf]

#print axioms cfActualFinPrefixDegree_take31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.OrderingSign
