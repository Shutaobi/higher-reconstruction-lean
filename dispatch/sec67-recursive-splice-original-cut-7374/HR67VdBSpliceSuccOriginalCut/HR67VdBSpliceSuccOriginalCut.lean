import HigherReconstruction.HR67VdBSpliceSuccLengthRetag
import HigherReconstruction.HR67VdBOriginalLengthCutAt

/-! In the original word, cutting after its first n+1 letters is the
same as taking the fixed first letter and cutting its actual tail
after n. The resulting path factors retain the original endpoints. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open CompletedGinzburg CompletedQuotient

universe u
variable {I J : Type u} (q : GradedQuiver I J) (n m : ℕ)

theorem vdBSpliceSuccOriginalCut_matches (z : OriginalWordJunction q (n+m)) :
    let tail := vdBOriginalLengthCutAt q n m z.val.2
    let p := originalJunctionEquiv q (n+m) z
    let cut := vdBOriginalLengthCutAt q (n+1) m (vdBSpliceSuccPathLeft q n m p)
    let first := (originalJunctionEquiv q n).symm cut.val.1
    first.val.1 = z.val.1 ∧ first.val.2 = tail.val.1 ∧ cut.val.2 = tail.val.2 := by
  let tail := vdBOriginalLengthCutAt q n m z.val.2
  let p := originalJunctionEquiv q (n+m) z
  let cut := vdBOriginalLengthCutAt q (n+1) m (vdBSpliceSuccPathLeft q n m p)
  let e := originalJunctionEquiv q n
  let j : OriginalWordJunction q n :=
    ⟨(z.val.1, tail.val.1), z.property.trans (vdBOriginalLengthCutAt_read q n m z.val.2).1.symm⟩
  have hp : cut.val.1 = e j := by
    apply Subtype.ext
    rfl
  have hj : e.symm cut.val.1 = j :=
    (congrArg e.symm hp).trans (e.symm_apply_apply j)
  have hr : cut.val.2 = tail.val.2 := by
    apply Subtype.ext
    rcases z with ⟨⟨a, ⟨⟨i, w, hw⟩, hlen⟩⟩, hi⟩
    change q.dst a = i at hi
    subst i
    rfl
  exact ⟨congrArg (fun t : OriginalWordJunction q n => t.val.1) hj,
    congrArg (fun t : OriginalWordJunction q n => t.val.2) hj, hr⟩

#print axioms vdBSpliceSuccOriginalCut_matches
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
