import HigherReconstruction.HR67GZOriginalLengthAppend

/-! Associativity of appending three composable original words is an
equality of their literal paths, preserving both marked endpoints
without a tensor-module convention. -/
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open CompletedGinzburg CompletedQuotient

universe u
variable {I J : Type u} (q : GradedQuiver I J)

theorem vdBOriginalPath_ext_read {p t : q.Path}
    (hs : p.start = t.start) (hw : p.arrows = t.arrows) : p = t := by
  rcases p with ⟨i, w, hv⟩
  rcases t with ⟨j, z, hz⟩
  change i = j at hs
  subst j
  change w = z at hw
  subst z
  rfl

theorem vdBOriginalLengthWordAppend_assoc_path {n m r : ℕ}
    (x : OriginalLengthWord q n) (y : OriginalLengthWord q m) (z : OriginalLengthWord q r)
    (hxy : originalWordFinish q n x = originalWordStart q m y)
    (hyz : originalWordFinish q m y = originalWordStart q r z) :
    let xy := originalLengthWordAppend q x y hxy
    let yz := originalLengthWordAppend q y z hyz
    (originalLengthWordAppend q xy z ((originalLengthWordAppend_finish q x y hxy).trans hyz)).val =
      (originalLengthWordAppend q x yz hxy).val := by
  apply vdBOriginalPath_ext_read q
  · rfl
  · exact List.append_assoc x.val.arrows y.val.arrows z.val.arrows

#print axioms vdBOriginalPath_ext_read
#print axioms vdBOriginalLengthWordAppend_assoc_path
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
