import HigherReconstruction.HR67GZOriginalLengthAppend

/-! Cut the actual length-(n+m) composable word at n. The suffix starts
at the terminal label of that very prefix. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open CompletedGinzburg CompletedQuotient

universe u
variable {I J : Type u} (q : GradedQuiver I J) (n m : ℕ)

abbrev VdBOriginalLengthJunction :=
  MatchingEndpointPair (originalWordFinish q n) (originalWordStart q m)

def vdBOriginalLengthCutAt (p : OriginalLengthWord q (n+m)) :
    VdBOriginalLengthJunction q n m := by
  let w := p.val.arrows
  let l := w.take n
  let t := w.drop n
  have hs : l ++ t = w := List.take_append_drop n w
  have hlen : w.length = n+m := p.property
  have hn : n ≤ w.length := by omega
  have hl : l.length = n := by
    change (w.take n).length = n
    rw [List.length_take, min_eq_left hn]
  have ht : t.length = m := by
    change (w.drop n).length = m
    rw [List.length_drop, hlen]
    omega
  have hv : q.Composable p.val.start (l ++ t) := hs.symm ▸ p.val.valid
  have hp := (composable_append q p.val.start l t).mp hv
  exact ⟨(⟨⟨p.val.start, l, hp.1⟩, hl⟩, ⟨⟨finish q p.val.start l, t, hp.2⟩, ht⟩), rfl⟩

theorem vdBOriginalLengthCutAt_read (p : OriginalLengthWord q (n+m)) :
    let c := vdBOriginalLengthCutAt q n m p
    c.val.1.val.start = p.val.start ∧
    c.val.1.val.arrows = p.val.arrows.take n ∧
    c.val.2.val.start = finish q p.val.start (p.val.arrows.take n) ∧
    c.val.2.val.arrows = p.val.arrows.drop n :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem vdBOriginalLengthCutAt_reappend (p : OriginalLengthWord q (n+m)) :
    let c := vdBOriginalLengthCutAt q n m p
    originalLengthWordAppend q c.val.1 c.val.2 c.property = p := by
  let c := vdBOriginalLengthCutAt q n m p
  apply Subtype.ext
  rcases p with ⟨⟨i, w, hw⟩, hl⟩
  let u : {t : List J // q.Composable i t} :=
    ⟨w.take n ++ w.drop n, (List.take_append_drop n w).symm ▸ hw⟩
  let v : {t : List J // q.Composable i t} := ⟨w, hw⟩
  have h : u = v := Subtype.ext (show u.val = v.val from List.take_append_drop n w)
  exact congrArg (fun z : {t : List J // q.Composable i t} => (⟨i, z.val, z.property⟩ : q.Path)) h

#print axioms vdBOriginalLengthCutAt_read
#print axioms vdBOriginalLengthCutAt_reappend
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
