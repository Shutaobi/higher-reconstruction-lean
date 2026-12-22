import HigherReconstruction.HR67VdBOriginalLengthPathAppendAssoc
import HigherReconstruction.HR67VdBOriginalLengthCutAt

/-! Exact other inverse for the native cut: when one appends a genuinely
matched pair of original paths, cutting at the length of the first
path reads those very two original factors. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open CompletedGinzburg CompletedQuotient

universe u
variable {I J : Type u} (q : GradedQuiver I J)

private theorem vdBListTakeDrop_append (u v : List J) :
    (u ++ v).take u.length = u ∧ (u ++ v).drop u.length = v := by
  induction u with
  | nil => exact ⟨rfl, rfl⟩
  | cons a u ih => exact ⟨congrArg (List.cons a) ih.1, ih.2⟩

theorem vdBOriginalLengthCutAt_append_factors {n m : ℕ}
    (x : OriginalLengthWord q n) (y : OriginalLengthWord q m)
    (h : originalWordFinish q n x = originalWordStart q m y) :
    vdBOriginalLengthCutAt q n m (originalLengthWordAppend q x y h) =
      (⟨(x, y), h⟩ : VdBOriginalLengthJunction q n m) := by
  let p := originalLengthWordAppend q x y h
  let c := vdBOriginalLengthCutAt q n m p
  have htake : p.val.arrows.take n = x.val.arrows := by
    change (x.val.arrows ++ y.val.arrows).take n = _
    exact (congrArg (fun d : ℕ => (x.val.arrows ++ y.val.arrows).take d) x.property).symm.trans
      (vdBListTakeDrop_append x.val.arrows y.val.arrows).1
  have hdrop : p.val.arrows.drop n = y.val.arrows := by
    change (x.val.arrows ++ y.val.arrows).drop n = _
    exact (congrArg (fun d : ℕ => (x.val.arrows ++ y.val.arrows).drop d) x.property).symm.trans
      (vdBListTakeDrop_append x.val.arrows y.val.arrows).2
  have hr := vdBOriginalLengthCutAt_read q n m p
  change c = (⟨(x, y), h⟩ : VdBOriginalLengthJunction q n m)
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    apply vdBOriginalPath_ext_read q
    · exact hr.1
    · exact hr.2.1.trans htake
  · apply Subtype.ext
    apply vdBOriginalPath_ext_read q
    · exact hr.2.2.1.trans ((congrArg (finish q p.val.start) htake).trans h)
    · exact hr.2.2.2.trans hdrop

#print axioms vdBOriginalLengthCutAt_append_factors
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
