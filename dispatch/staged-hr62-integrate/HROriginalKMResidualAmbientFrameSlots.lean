import D5GeoKMOriginalResidualAmbientFlipXor

/-!
The standard frames of the four actual projective factors and their
exact cut sets.  No normal form or ambient graph closure is assumed:
in a triple every slot that changes at all is inverted, and each
returning sign switch cancels literally.
-/

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalResidualAmbientFrameSlots

abbrev Frame := Fin 4 → Bool

def frameDiff (f g : Frame) : Finset (Fin 4) :=
  Finset.univ.filter (fun j => f j ≠ g j)

theorem frameDiff_mem (f g : Frame) (j : Fin 4) :
    j ∈ frameDiff f g ↔ f j ≠ g j := by
  simp only [frameDiff, Finset.mem_filter, Finset.mem_univ, true_and]

theorem frameDiff_self (f : Frame) : frameDiff f f = ∅ := by
  ext j
  simp [frameDiff_mem]

theorem frameDiff_symm (f g : Frame) : frameDiff f g = frameDiff g f := by
  ext j
  simp only [frameDiff_mem, ne_comm]

private theorem boolDifference_xor :
    ∀ a b c : Bool, ((a ≠ b ∧ ¬ (b ≠ c)) ∨ (b ≠ c ∧ ¬ (a ≠ b))) ↔ a ≠ c := by
  decide

theorem frameDiff_xor (f g h : Frame) :
    switchXor (frameDiff f g) (frameDiff g h) = frameDiff f h := by
  ext j
  simpa only [mem_switchXor, frameDiff_mem] using boolDifference_xor (f j) (g j) (h j)

def frameTriple (f g h : Frame) : Finset (Fin 4) :=
  frameDiff f g ∪ frameDiff f h

theorem frameTriple_cycle (f g h : Frame) :
    frameTriple f g h = frameTriple g h f := by
  ext j
  simp only [frameTriple, Finset.mem_union, frameDiff_mem]
  cases hf : f j <;> cases hg : g j <;> cases hh : h j <;> simp [hf, hg, hh]

theorem frameDiff_subset_triple_middle (f g h : Frame) :
    frameDiff g h ⊆ frameTriple f g h := by
  rw [frameTriple_cycle]
  exact Finset.subset_union_left

#print axioms frameDiff_mem
#print axioms frameDiff_self
#print axioms frameDiff_symm
#print axioms frameDiff_xor
#print axioms frameTriple_cycle
#print axioms frameDiff_subset_triple_middle

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalResidualAmbientFrameSlots
