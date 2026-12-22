import HigherReconstruction.HR67VdBOriginalLengthCutAt

/-! Two actual nested cuts of the same native word yield the ordered
three factors with both junctions, both exterior labels, and the
literal concatenation of their arrow lists. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open CompletedGinzburg CompletedQuotient

universe u
variable {I J : Type u} (q : GradedQuiver I J) (n m r : ℕ)

theorem vdBOriginalThreeCutLeft_endpoints (p : OriginalLengthWord q ((n+m)+r)) :
    let c := vdBOriginalLengthCutAt q (n+m) r p
    let d := vdBOriginalLengthCutAt q n m c.val.1
    p.val.start = d.val.1.val.start ∧
      originalWordFinish q n d.val.1 = originalWordStart q m d.val.2 ∧
      originalWordFinish q m d.val.2 = originalWordStart q r c.val.2 ∧
      originalWordFinish q ((n+m)+r) p = originalWordFinish q r c.val.2 ∧
      p.val.arrows = (d.val.1.val.arrows ++ d.val.2.val.arrows) ++ c.val.2.val.arrows := by
  let c := vdBOriginalLengthCutAt q (n+m) r p
  let d := vdBOriginalLengthCutAt q n m c.val.1
  let ab := originalLengthWordAppend q d.val.1 d.val.2 d.property
  let abc := originalLengthWordAppend q c.val.1 c.val.2 c.property
  have hd : ab = c.val.1 := vdBOriginalLengthCutAt_reappend q n m c.val.1
  have hc : abc = p := vdBOriginalLengthCutAt_reappend q (n+m) r p
  have hs : p.val.start = d.val.1.val.start :=
    ((vdBOriginalLengthCutAt_read q n m c.val.1).1.trans
      (vdBOriginalLengthCutAt_read q (n+m) r p).1).symm
  have hm : originalWordFinish q m d.val.2 = originalWordStart q r c.val.2 := by
    calc
      _ = originalWordFinish q (n+m) ab :=
        (originalLengthWordAppend_finish q d.val.1 d.val.2 d.property).symm
      _ = originalWordFinish q (n+m) c.val.1 := congrArg (originalWordFinish q (n+m)) hd
      _ = _ := c.property
  have ht : originalWordFinish q ((n+m)+r) p = originalWordFinish q r c.val.2 := by
    calc
      _ = originalWordFinish q ((n+m)+r) abc :=
        (congrArg (originalWordFinish q ((n+m)+r)) hc).symm
      _ = _ := originalLengthWordAppend_finish q c.val.1 c.val.2 c.property
  refine ⟨hs, d.property, hm, ht, ?_⟩
  calc
    _ = abc.val.arrows :=
      (congrArg (fun w : OriginalLengthWord q ((n+m)+r) => w.val.arrows) hc).symm
    _ = ab.val.arrows ++ c.val.2.val.arrows :=
      (congrArg (fun w : OriginalLengthWord q (n+m) => w.val.arrows ++ c.val.2.val.arrows) hd).symm
    _ = _ := rfl

#print axioms vdBOriginalThreeCutLeft_endpoints
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
