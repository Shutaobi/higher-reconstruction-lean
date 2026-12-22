import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOrderedRawDetector21

/-! Rejected raw words are sent to zero by the same fixed ordered
detector. The actual off and high μ generators, in arbitrary original
pure block-word contexts, are two local checks of that detector. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular
open scoped Classical
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

theorem relativeCOSOrderedWordFilter_rejectWord21 (i j : Slot.{0}) (n : ℤ)
    (bs : List (NonemptyBlock21 (relativeRawDegreeIndex21 S)))
    (h : ¬relativeCOSOrderedDetectorAccepts21 S i j n (FreeMonoid.ofList bs)) :
    relativeCOSOrderedWordFilter21 S K i j n (word (k:=K) bs) = 0 := by
  apply Subtype.ext
  apply Finsupp.ext
  intro w
  change (Finsupp.filter (relativeCOSOrderedDetectorAccepts21 S i j n) (word (k:=K) bs)) w = 0
  by_cases hw : w ∈ (word (k:=K) bs).support
  · have he : w = FreeMonoid.ofList bs := Finset.mem_singleton.mp
      (Finsupp.support_single_subset (a:=FreeMonoid.ofList bs) (b:=(1:K)) hw)
    subst w
    rw [Finsupp.filter_apply, if_neg h]
  · have hz : (word (k:=K) bs) w = 0 := by
      simpa [Finsupp.mem_support_iff] using hw
    simp only [Finsupp.filter_apply, hz, ite_self]

theorem relativeCOSOrderedRawDetector_rejectWord21 (i j : Slot.{0}) (n : ℤ)
    (bs : List (NonemptyBlock21 (relativeRawDegreeIndex21 S)))
    (h : ¬relativeCOSOrderedDetectorAccepts21 S i j n (FreeMonoid.ofList bs)) :
    relativeCOSOrderedRawDetector21 S K i j n (rawCobBlockWord21 K bs) = 0 := by
  change (relativeCOSOrderedKernelSpan21 S K i j n).mkQ
    (relativeCOSOrderedWordFilter21 S K i j n
      (rawCobWordCoordinates21 K (relativeRawDegreeIndex21 S) (rawCobBlockWord21 K bs))) = 0
  rw [rawCobWordCoordinates_word21, relativeCOSOrderedWordFilter_rejectWord21 S K i j n bs h, map_zero]

theorem relativeCOSOrderedRawDetector_offContext21 (i j : Slot.{0}) (n : ℤ)
    (pre post : List (NonemptyBlock21 (relativeRawDegreeIndex21 S)))
    (b : NonemptyBlock21 (relativeRawDegreeIndex21 S))
    (hoff : ¬∃ u v, S.matrixIncidence.Path u v (relativeOldBlock21 S b)) :
    relativeCOSOrderedRawDetector21 S K i j n (rawCobBlockWord21 K (pre ++ (b :: post))) = 0 := by
  apply relativeCOSOrderedRawDetector_rejectWord21
  intro h
  have hp : S.matrixIncidence.Path i j (((pre ++ (b :: post)).map (relativeOldBlock21 S)).flatten) := h.2.1
  have hp' : S.matrixIncidence.Path i j
      ((pre.map (relativeOldBlock21 S)).flatten ++
        (relativeOldBlock21 S b ++ (post.map (relativeOldBlock21 S)).flatten)) := by
    simpa only [List.map_append, List.flatten_append, List.map_cons, List.flatten_cons] using hp
  obtain ⟨u,_,hq⟩ := FiniteTw.Composable.cut (G:=S.matrixIncidence) hp'
  obtain ⟨v,hb,_⟩ := FiniteTw.Composable.cut (G:=S.matrixIncidence) hq
  exact hoff ⟨u,v,hb⟩

theorem relativeCOSOrderedRawDetector_highContext21 (i j : Slot.{0}) (n : ℤ)
    (pre post : List (NonemptyBlock21 (relativeRawDegreeIndex21 S)))
    (a : Slot.{0}) (b : NonemptyBlock21 (relativeRawDegreeIndex21 S))
    (hu : relativeRawUnitLetter21 S a ∈ b.val) (hl : 2 ≤ b.val.length) :
    relativeCOSOrderedRawDetector21 S K i j n (rawCobBlockWord21 K (pre ++ (b :: post))) = 0 := by
  by_cases h : relativeCOSOrderedDetectorAccepts21 S i j n (FreeMonoid.ofList (pre ++ (b :: post)))
  · let w := pre ++ (b :: post)
    have h0 : w ≠ [] := h.1
    have hp : S.matrixIncidence.Path i j ((w.map (relativeOldBlock21 S)).flatten) := h.2.1
    have hn : rawCobBlockWeight21 w = n := h.2.2
    change relativeCOSOrderedRawDetector21 S K i j n (rawCobBlockWord21 K w) = 0
    rw [relativeCOSOrderedRawDetector_atom21 S K i j n w h0 hp hn,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span
      (show RelativeCOSOrderedKernelWord21 S K i j n
        (relativeOrderedPositiveWordAtom21 S K i j n w h0 hp hn) from
        .high a b pre post hu hl hp hn)
  · exact relativeCOSOrderedRawDetector_rejectWord21 S K i j n _ h

#print axioms relativeCOSOrderedWordFilter_rejectWord21
#print axioms relativeCOSOrderedRawDetector_rejectWord21
#print axioms relativeCOSOrderedRawDetector_offContext21
#print axioms relativeCOSOrderedRawDetector_highContext21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
