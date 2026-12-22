import HigherReconstruction.HR67VdBOriginalLengthCutAt
import HigherReconstruction.HR67VdBOriginalLengthZero

/-! Cutting the actual word at length n isolates its literal last
letter. The prefix and that letter retain the source, junction, and
finish of the same word; no retag is needed for n+1. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open CompletedGinzburg CompletedQuotient

universe u
variable {I J : Type u} (q : GradedQuiver I J) (n : ℕ)

theorem vdBOriginalLengthCutLast_reads (p : OriginalLengthWord q (n+1)) :
    let c := vdBOriginalLengthCutAt q n 1 p
    let j := (originalJunctionEquiv q 0).symm c.val.2
    p.val.start = c.val.1.val.start ∧
      p.val.arrows = c.val.1.val.arrows ++ [j.val.1] ∧
      originalWordFinish q n c.val.1 = q.src j.val.1 ∧
      originalWordFinish q (n+1) p = q.dst j.val.1 := by
  let c := vdBOriginalLengthCutAt q n 1 p
  let e := originalJunctionEquiv q 0
  let j := e.symm c.val.2
  have he : e j = c.val.2 := e.apply_symm_apply c.val.2
  have hj := originalJunctionEquiv_reads q 0 j
  have hnil : j.val.2.val.arrows = [] := List.length_eq_zero_iff.mp j.val.2.property
  have hletters : c.val.2.val.arrows = [j.val.1] := by
    calc
      _ = (e j).val.arrows :=
        (congrArg (fun w : OriginalLengthWord q 1 => w.val.arrows) he).symm
      _ = j.val.1 :: j.val.2.val.arrows := hj.2.1
      _ = _ := by rw [hnil]
  have hstart : originalWordStart q 1 c.val.2 = q.src j.val.1 :=
    ((congrArg (originalWordStart q 1) he).symm).trans hj.1
  have hfinish : originalWordFinish q 1 c.val.2 = q.dst j.val.1 := by
    calc
      _ = originalWordFinish q 1 (e j) := (congrArg (originalWordFinish q 1) he).symm
      _ = originalWordFinish q 0 j.val.2 := hj.2.2
      _ = originalWordStart q 0 j.val.2 := vdBOriginalLengthZero_finishes q j.val.2
      _ = _ := j.property.symm
  let a := originalLengthWordAppend q c.val.1 c.val.2 c.property
  have ha : a = p := vdBOriginalLengthCutAt_reappend q n 1 p
  refine ⟨(vdBOriginalLengthCutAt_read q n 1 p).1.symm, ?_, c.property.trans hstart, ?_⟩
  · calc
      _ = a.val.arrows :=
        (congrArg (fun w : OriginalLengthWord q (n+1) => w.val.arrows) ha).symm
      _ = _ := congrArg (fun w : List J => c.val.1.val.arrows ++ w) hletters
  · calc
      _ = originalWordFinish q (n+1) a := (congrArg (originalWordFinish q (n+1)) ha).symm
      _ = originalWordFinish q 1 c.val.2 := originalLengthWordAppend_finish q c.val.1 c.val.2 c.property
      _ = _ := hfinish

#print axioms vdBOriginalLengthCutLast_reads
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
