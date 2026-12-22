import HigherReconstruction.HR67VdBOriginalLengthCutAt

/-! One-head associativity seed: cut the original tail, retain the
same first letter, and compare the two associations as the literal
same original path. Thus start, finish, and the cut labels are not
transported through a scalar-action convention. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open CompletedGinzburg CompletedQuotient

universe u
variable {I J : Type u} (q : GradedQuiver I J) (n m : ℕ)

def vdBOriginalPrependAtCut (z : OriginalWordJunction q (n+m)) :
    OriginalWordJunction q n := by
  let c := vdBOriginalLengthCutAt q n m z.val.2
  have hs : originalWordStart q n c.val.1 = originalWordStart q (n+m) z.val.2 :=
    (vdBOriginalLengthCutAt_read q n m z.val.2).1
  exact ⟨(z.val.1, c.val.1), z.property.trans hs.symm⟩

theorem vdBOriginalPrependAtCut_join (z : OriginalWordJunction q (n+m)) :
    let c := vdBOriginalLengthCutAt q n m z.val.2
    originalJunctionAppend q (vdBOriginalPrependAtCut q n m z) c.val.2 c.property = z := by
  let c := vdBOriginalLengthCutAt q n m z.val.2
  change originalJunctionAppend q (vdBOriginalPrependAtCut q n m z) c.val.2 c.property = z
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · exact vdBOriginalLengthCutAt_reappend q n m z.val.2

theorem vdBOriginalPrependAtCut_same_path (z : OriginalWordJunction q (n+m)) :
    let c := vdBOriginalLengthCutAt q n m z.val.2
    let j := vdBOriginalPrependAtCut q n m z
    (originalLengthWordAppend q (originalJunctionEquiv q n j) c.val.2
        ((originalPrependAtJunction_finish q n j).trans c.property)).val =
      (originalJunctionEquiv q (n+m) z).val := by
  let c := vdBOriginalLengthCutAt q n m z.val.2
  let j := vdBOriginalPrependAtCut q n m z
  change (originalLengthWordAppend q (originalJunctionEquiv q n j) c.val.2
      ((originalPrependAtJunction_finish q n j).trans c.property)).val =
    (originalJunctionEquiv q (n+m) z).val
  calc
    _ = (originalJunctionEquiv q (n+m) (originalJunctionAppend q j c.val.2 c.property)).val :=
      (originalJunctionEquiv_append q j c.val.2 c.property).symm
    _ = _ :=
      congrArg (fun y : OriginalWordJunction q (n+m) => (originalJunctionEquiv q (n+m) y).val)
        (vdBOriginalPrependAtCut_join q n m z)

#print axioms vdBOriginalPrependAtCut_join
#print axioms vdBOriginalPrependAtCut_same_path
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
