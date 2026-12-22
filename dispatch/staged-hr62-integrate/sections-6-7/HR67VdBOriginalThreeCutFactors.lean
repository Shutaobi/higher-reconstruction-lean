import HigherReconstruction.HR67VdBOriginalLengthCutAppend

/-! The two orders of three cuts of the same original word recover
the identical three composable original factors. The only transport
on the output word is the proof of associativity of its length. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open CompletedGinzburg CompletedQuotient

universe u
variable {I J : Type u} (q : GradedQuiver I J)
  (n m r : ℕ)

def vdBOriginalPathAddAssoc (p : OriginalLengthWord q ((n+m)+r)) :
    OriginalLengthWord q (n+(m+r)) :=
  ⟨p.val, p.property.trans (Nat.add_assoc n m r)⟩

def vdBOriginalThreeCutLeft (p : OriginalLengthWord q ((n+m)+r)) :
    OriginalLengthWord q n × (OriginalLengthWord q m × OriginalLengthWord q r) :=
  let c := vdBOriginalLengthCutAt q (n+m) r p
  let d := vdBOriginalLengthCutAt q n m c.val.1
  (d.val.1, d.val.2, c.val.2)

def vdBOriginalThreeCutRight (p : OriginalLengthWord q ((n+m)+r)) :
    OriginalLengthWord q n × (OriginalLengthWord q m × OriginalLengthWord q r) :=
  let c := vdBOriginalLengthCutAt q n (m+r) (vdBOriginalPathAddAssoc q n m r p)
  let d := vdBOriginalLengthCutAt q m r c.val.2
  (c.val.1, d.val.1, d.val.2)

theorem vdBOriginalThreeCut_factors (p : OriginalLengthWord q ((n+m)+r)) :
    vdBOriginalThreeCutRight q n m r p = vdBOriginalThreeCutLeft q n m r p := by
  let c := vdBOriginalLengthCutAt q (n+m) r p
  let d := vdBOriginalLengthCutAt q n m c.val.1
  let a : OriginalLengthWord q n := d.val.1
  let b : OriginalLengthWord q m := d.val.2
  let z : OriginalLengthWord q r := c.val.2
  have hab : originalWordFinish q n a = originalWordStart q m b := d.property
  let ab := originalLengthWordAppend q a b hab
  have habc : ab = c.val.1 := vdBOriginalLengthCutAt_reappend q n m c.val.1
  have h₁ : originalWordFinish q (n+m) ab = originalWordFinish q m b :=
    originalLengthWordAppend_finish q a b hab
  have h₂ : originalWordFinish q (n+m) ab = originalWordStart q r z :=
    (congrArg (originalWordFinish q (n+m)) habc).trans c.property
  have hbz : originalWordFinish q m b = originalWordStart q r z := h₁.symm.trans h₂
  let bz := originalLengthWordAppend q b z hbz
  let p' := vdBOriginalPathAddAssoc q n m r p
  have h3 : (originalLengthWordAppend q ab z (h₁.trans hbz)).val =
      (originalLengthWordAppend q c.val.1 z c.property).val := by
    apply vdBOriginalPath_ext_read q
    · exact congrArg (originalWordStart q (n+m)) habc
    · exact congrArg (fun t : OriginalLengthWord q (n+m) => t.val.arrows ++ z.val.arrows) habc
  have hwhole : originalLengthWordAppend q a bz hab = p' := by
    apply Subtype.ext
    calc
      _ = (originalLengthWordAppend q ab z (h₁.trans hbz)).val :=
        (vdBOriginalLengthWordAppend_assoc_path q a b z hab hbz).symm
      _ = (originalLengthWordAppend q c.val.1 z c.property).val := h3
      _ = p.val := congrArg Subtype.val (vdBOriginalLengthCutAt_reappend q (n+m) r p)
      _ = p'.val := rfl
  let e := vdBOriginalLengthCutAt q n (m+r) p'
  have he : e = (⟨(a,bz),hab⟩ : VdBOriginalLengthJunction q n (m+r)) :=
    (congrArg (vdBOriginalLengthCutAt q n (m+r)) hwhole).symm.trans
      (vdBOriginalLengthCutAt_append_factors q a bz hab)
  have hea : e.val.1 = a :=
    congrArg (fun w : VdBOriginalLengthJunction q n (m+r) => w.val.1) he
  have hebz : e.val.2 = bz :=
    congrArg (fun w : VdBOriginalLengthJunction q n (m+r) => w.val.2) he
  have hef : vdBOriginalLengthCutAt q m r e.val.2 = (⟨(b,z),hbz⟩ : VdBOriginalLengthJunction q m r) :=
    (congrArg (vdBOriginalLengthCutAt q m r) hebz).trans
      (vdBOriginalLengthCutAt_append_factors q b z hbz)
  change (e.val.1, (vdBOriginalLengthCutAt q m r e.val.2).val) = (a, (b,z))
  exact Prod.ext hea (congrArg Subtype.val hef)

#print axioms vdBOriginalThreeCut_factors
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
