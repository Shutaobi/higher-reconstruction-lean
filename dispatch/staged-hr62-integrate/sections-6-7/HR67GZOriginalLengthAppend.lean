import HigherReconstruction.HR67GZOriginalJunctionEquiv

/-! First-letter splitting respects literal concatenation of composable
native paths, before any completion or comparison of differentials. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords
open CompletedQuotient CompletedGinzburg
open CompletedPathProduct (wordDegree)
universe u
variable {I J : Type u} (q : GradedQuiver I J)
variable {n m : ℕ}

def originalLengthWordAppend (p : OriginalLengthWord q n) (t : OriginalLengthWord q m)
    (h : originalWordFinish q n p = originalWordStart q m t) : OriginalLengthWord q (n+m) := by
  have h' : finish q p.val.start p.val.arrows = t.val.start := h
  have ht : q.Composable (finish q p.val.start p.val.arrows) t.val.arrows :=
    h'.symm ▸ t.val.valid
  refine ⟨⟨p.val.start, p.val.arrows ++ t.val.arrows,
    (composable_append q p.val.start p.val.arrows t.val.arrows).mpr ⟨p.val.valid, ht⟩⟩, ?_⟩
  change (p.val.arrows ++ t.val.arrows).length = n+m
  rw [List.length_append, p.property, t.property]

theorem originalLengthWordAppend_finish (p : OriginalLengthWord q n) (t : OriginalLengthWord q m)
    (h : originalWordFinish q n p = originalWordStart q m t) :
    originalWordFinish q (n+m) (originalLengthWordAppend q p t h) = originalWordFinish q m t := by
  have h' : finish q p.val.start p.val.arrows = t.val.start := h
  change finish q p.val.start (p.val.arrows ++ t.val.arrows) = finish q t.val.start t.val.arrows
  rw [finish_append, h']

theorem originalLengthWordAppend_degree (p : OriginalLengthWord q n) (t : OriginalLengthWord q m)
    (h : originalWordFinish q n p = originalWordStart q m t) :
    wordDegree q (originalLengthWordAppend q p t h).val.arrows =
      wordDegree q p.val.arrows + wordDegree q t.val.arrows :=
  CompletedPathProduct.degree_append q p.val.arrows t.val.arrows

/-- Append at the tail of the junction without changing its original first
letter or its middle incidence. -/
def originalJunctionAppend (z : OriginalWordJunction q n) (t : OriginalLengthWord q m)
    (h : originalWordFinish q n z.val.2 = originalWordStart q m t) :
    OriginalWordJunction q (n+m) :=
  ⟨(z.val.1, originalLengthWordAppend q z.val.2 t h), z.property⟩

/-- The same native Path on both routes: prepend after appending to the
suffix, or append after prepending. Only their length proofs are indexed
by different associations of addition. -/
theorem originalJunctionEquiv_append (z : OriginalWordJunction q n) (t : OriginalLengthWord q m)
    (h : originalWordFinish q n z.val.2 = originalWordStart q m t) :
    (originalJunctionEquiv q (n+m) (originalJunctionAppend q z t h)).val =
      (originalLengthWordAppend q (originalJunctionEquiv q n z) t
        ((originalPrependAtJunction_finish q n z).trans h)).val := rfl

#print axioms originalLengthWordAppend_finish
#print axioms originalLengthWordAppend_degree
#print axioms originalJunctionEquiv_append
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
