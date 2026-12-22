import HigherReconstruction.LQProof

/-! The off-diagonal cancellation at the first cut, on two genuine
BarTriangular partitions. The later refinement may be anywhere in the
suffix, including in its first block. No replacement partition type. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open Characteristic.Unfold BarTriangular BarVariation BarCoderivation BarMarked HHBarMap

private theorem trueCutPartners21 {A : Type} (a : A) {w : List A}
    {p : List (List A)} (h : p ∈ cuts w) (hn : p ≠ []) :
    [a] :: p ∈ cuts (a :: w) ∧
      p.modifyHead (List.cons a) ∈ cuts (a :: w) := by
  cases p with
  | nil => exact (hn rfl).elim
  | cons b s =>
    constructor
    · rw [cuts_cons]
      exact List.mem_flatMap.mpr ⟨b :: s,h,by simp [prepend]⟩
    · change (a :: b) :: s ∈ cuts (a :: w)
      rw [cuts_cons]
      exact List.mem_flatMap.mpr ⟨b :: s,h,by simp [prepend]⟩

/-- P lists the completed suffix blocks before the block cut as l|r.
In dH the first a is joined to the suffix; in Hd it is a separate block.
Their native total split exponents differ by one. Both summands are at
the very same joined, refined list, not just lists of the same degree. -/
theorem originalCOS_firstCut_laterSplit_cancel21 {k A : Type} [Field k]
    (g : A → ℤ) (a : A) (w l r : List A) (P T : List (List A))
    (old : P ++ (l ++ r) :: T ∈ cuts w) (hl : l ≠ []) (hr : r ≠ []) :
    let q := P ++ l :: r :: T
    let degs := fun bs : List (List A) => (bs.map (fun b => degree g b + 1)).sum
    let j0 := match P with
      | [] => degree g (a :: l)
      | b :: bs => degs ((a :: b) :: bs) + degree g l
    let j1 := degs ([a] :: P) + degree g l
    [a] :: q ∈ cuts (a :: w) ∧ q.modifyHead (List.cons a) ∈ cuts (a :: w) ∧
      (Finsupp.single (q.modifyHead (List.cons a))
          ((-koszulSign k j1) * koszulSign k (g a + 1)) +
        Finsupp.single (q.modifyHead (List.cons a))
          (koszulSign k (g a + 1) * (-koszulSign k j0)) :
        List (List A) →₀ k) = 0 := by
  classical
  obtain ⟨hw,nonempty⟩ := cut_blocks old
  have refined : P ++ l :: r :: T ∈ cuts w := by
    apply cuts_exhaustive
    · simpa only [List.flatten_append,List.flatten_cons,List.append_assoc] using hw
    · intro x hx
      simp only [List.mem_append,List.mem_cons] at hx
      rcases hx with hp | rfl | rfl | ht
      · exact nonempty _ (List.mem_append.mpr (Or.inl hp))
      · exact hl
      · exact hr
      · exact nonempty _ (List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ ht)))
  have partners := trueCutPartners21 a refined (by cases P <;> simp)
  refine ⟨partners.1,partners.2,?_⟩
  let degs := fun bs : List (List A) => (bs.map (fun b => degree g b + 1)).sum
  let j0 := match P with
    | [] => degree g (a :: l)
    | b :: bs => degs ((a :: b) :: bs) + degree g l
  have offset : degs ([a] :: P) + degree g l = j0 + 1 := by
    cases P <;> simp [j0,degs,degree] <;> omega
  have s1 : koszulSign k (1:ℤ) = -1 := by norm_num [koszulSign]
  have succSign (d : ℤ) : koszulSign k (d + 1) = -koszulSign k d := by
    rw [koszulSign_add,s1,mul_neg_one]
  have zeroCoeff : (-koszulSign k (degs ([a] :: P) + degree g l)) *
      koszulSign k (g a + 1) + koszulSign k (g a + 1) * (-koszulSign k j0) = 0 := by
    rw [offset,succSign j0]
    ring
  rw [← Finsupp.single_add]
  have he := congrArg (fun c : k =>
    (Finsupp.single ((P ++ l :: r :: T).modifyHead (List.cons a)) c : List (List A) →₀ k))
    zeroCoeff
  cases P <;> exact he.trans (Finsupp.single_zero _)

#print axioms originalCOS_firstCut_laterSplit_cancel21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
