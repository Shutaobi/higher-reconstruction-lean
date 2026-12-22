import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOrderedPlacedLeftUnitReflection21
import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOrderedRawDetectorUnitDeletion21

/-! The actual left absorption relation under the fixed ordered raw
detector in original pure word contexts. If either original word
has a path, its reflected cut feeds the checked local deletion on
the same ordered quotient and degree; otherwise both words vanish. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

theorem relativeCOSOrderedRawDetector_leftAbsorbContext21 {i j a z : Slot.{0}} (n : ℤ)
    (pre post : List (NonemptyBlock21 (relativeRawDegreeIndex21 S)))
    (b : NonemptyBlock21 (relativeRawDegreeIndex21 S))
    (hb : S.matrixIncidence.Path a z (relativeOldBlock21 S b)) :
    relativeCOSOrderedRawDetector21 S K i j n
        (rawCobBlockWord21 K (pre ++ (relativeCOSLocalUnitBlock21 S a :: b :: post))) =
      relativeCOSOrderedRawDetector21 S K i j n (rawCobBlockWord21 K (pre ++ (b :: post))) := by
  classical
  let w := pre ++ (relativeCOSLocalUnitBlock21 S a :: b :: post)
  let v := pre ++ (b :: post)
  by_cases h : S.matrixIncidence.Path i j ((w.map (relativeOldBlock21 S)).flatten) ∨
      S.matrixIncidence.Path i j ((v.map (relativeOldBlock21 S)).flatten)
  · obtain ⟨hpre,hpost⟩ := relativeCOSPlacedLeftUnit_pathReflection21 S pre post b hb h
    have hne : pre ++ (b :: post) ≠ [] := fun e =>
      List.cons_ne_nil _ _ (List.append_eq_nil_iff.mp e).2
    exact relativeCOSOrderedRawDetector_eraseLocalUnit21 S K n pre (b :: post) hpre hpost hne
  · have hw : ¬relativeCOSOrderedDetectorAccepts21 S i j n (FreeMonoid.ofList w) :=
      fun p => h (Or.inl p.2.1)
    have hv : ¬relativeCOSOrderedDetectorAccepts21 S i j n (FreeMonoid.ofList v) :=
      fun p => h (Or.inr p.2.1)
    exact (relativeCOSOrderedRawDetector_rejectWord21 S K i j n w hw).trans
      (relativeCOSOrderedRawDetector_rejectWord21 S K i j n v hv).symm

theorem relativeCOSOrderedRawDetector_vertexContext21 (i j a : Slot.{0}) (n : ℤ)
    (pre post : List (NonemptyBlock21 (relativeRawDegreeIndex21 S))) :
    relativeCOSOrderedRawDetector21 S K i j n
        (rawCobBlockWord21 K
          (pre ++ (relativeCOSLocalUnitBlock21 S a :: relativeCOSLocalUnitBlock21 S a :: post))) =
      relativeCOSOrderedRawDetector21 S K i j n
        (rawCobBlockWord21 K (pre ++ (relativeCOSLocalUnitBlock21 S a :: post))) :=
  relativeCOSOrderedRawDetector_leftAbsorbContext21 S K (i:=i) (j:=j) n pre post
    (relativeCOSLocalUnitBlock21 S a) (relativeCOSLocalUnitBlock_path21 S a)

#print axioms relativeCOSOrderedRawDetector_leftAbsorbContext21
#print axioms relativeCOSOrderedRawDetector_vertexContext21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
