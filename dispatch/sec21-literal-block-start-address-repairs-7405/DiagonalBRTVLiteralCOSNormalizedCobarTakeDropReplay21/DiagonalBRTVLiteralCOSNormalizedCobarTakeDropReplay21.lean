import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarOriginalPrefix21

/-! Replay the literal local take and drop on the exact original clean
list. The already found block and its address are inputs: no second
search for the block, no mask construction, and no support estimate. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
variable {J : ℤ → Type} (u : Sigma J)

theorem normalizedCobFlatten_takeDropAtBlock21 (xs : List (CleanBlock21 u))
    (i : Fin xs.length) (p t : ℕ)
    (hAddress : (normalizedCobFlatten21 u (xs.take i.val)).length +
      ((xs.get i).val.val.take t).length = p) :
    (normalizedCobFlatten21 u xs).take p =
      normalizedCobFlatten21 u (xs.take i.val) ++ (xs.get i).val.val.take t ∧
    (normalizedCobFlatten21 u xs).drop p =
      (xs.get i).val.val.drop t ++ normalizedCobFlatten21 u (xs.drop (i.val+1)) := by
  let L := xs.take i.val
  let R := xs.drop (i.val+1)
  let b := xs.get i
  let v := b.val.val.take t
  let z := b.val.val.drop t
  have hi : L ++ [b] = xs.take (i.val+1) :=
    (congrArg (fun c : CleanBlock21 u => L ++ [c]) (List.get_eq_getElem (l:=xs) (i:=i))).trans
      (List.take_append_getElem i.isLt)
  have hxs : L ++ [b] ++ R = xs :=
    (congrArg (fun ys => ys ++ R) hi).trans (List.take_append_drop (i.val+1) xs)
  have hb : b.val.val = v ++ z := (List.take_append_drop t b.val.val).symm
  have hflat : normalizedCobFlatten21 u xs =
      (normalizedCobFlatten21 u L ++ v) ++ (z ++ normalizedCobFlatten21 u R) :=
    (congrArg (normalizedCobFlatten21 u) hxs).symm.trans
      (normalizedCobFlatten_atRefinement21 u L R b v z hb)
  have hL : (normalizedCobFlatten21 u L ++ v).length = p := by
    rw [List.length_append]
    exact hAddress
  exact ⟨(congrArg (fun w : List (Sigma J) => w.take p) hflat).trans (List.take_left' hL),
    (congrArg (fun w : List (Sigma J) => w.drop p) hflat).trans (List.drop_left' hL)⟩

#print axioms normalizedCobFlatten_takeDropAtBlock21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
