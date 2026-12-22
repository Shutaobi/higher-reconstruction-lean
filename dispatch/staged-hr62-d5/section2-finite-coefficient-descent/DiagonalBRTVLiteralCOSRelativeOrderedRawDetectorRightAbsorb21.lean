import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOrderedPlacedRightUnitReflection21
import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOrderedRawDetectorUnitDeletion21

/-! Right absorption under the actual ordered detector, with the
original b in the prefix on both sides of the local unit deletion.
Only bracketings of the same ordered lists are changed, never a
label, degree, relation span or endpoint. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

theorem relativeCOSOrderedRawDetector_rightAbsorbContext21 {i j a z : Slot.{0}} (n : ℤ)
    (pre post : List (NonemptyBlock21 (relativeRawDegreeIndex21 S)))
    (b : NonemptyBlock21 (relativeRawDegreeIndex21 S))
    (hb : S.matrixIncidence.Path a z (relativeOldBlock21 S b)) :
    relativeCOSOrderedRawDetector21 S K i j n
        (rawCobBlockWord21 K (pre ++ (b :: relativeCOSLocalUnitBlock21 S z :: post))) =
      relativeCOSOrderedRawDetector21 S K i j n (rawCobBlockWord21 K (pre ++ (b :: post))) := by
  classical
  let w := pre ++ (b :: relativeCOSLocalUnitBlock21 S z :: post)
  let v := pre ++ (b :: post)
  by_cases h : S.matrixIncidence.Path i j ((w.map (relativeOldBlock21 S)).flatten) ∨
      S.matrixIncidence.Path i j ((v.map (relativeOldBlock21 S)).flatten)
  · obtain ⟨hpre,hpost⟩ := relativeCOSPlacedRightUnit_pathReflection21 S pre post b hb h
    have hne : (pre ++ [b]) ++ post ≠ [] := by
      intro e
      have ef : pre ++ [b] = [] := (List.append_eq_nil_iff.mp e).1
      exact List.cons_ne_nil _ _ (List.append_eq_nil_iff.mp ef).2
    have hd := relativeCOSOrderedRawDetector_eraseLocalUnit21 S K n (pre ++ [b]) post hpre hpost hne
    have ew : (pre ++ [b]) ++ (relativeCOSLocalUnitBlock21 S z :: post) = w :=
      List.append_assoc pre [b] _
    have ev : (pre ++ [b]) ++ post = v := List.append_assoc pre [b] post
    rw [ew,ev] at hd
    exact hd
  · have hw : ¬relativeCOSOrderedDetectorAccepts21 S i j n (FreeMonoid.ofList w) :=
      fun p => h (Or.inl p.2.1)
    have hv : ¬relativeCOSOrderedDetectorAccepts21 S i j n (FreeMonoid.ofList v) :=
      fun p => h (Or.inr p.2.1)
    exact (relativeCOSOrderedRawDetector_rejectWord21 S K i j n w hw).trans
      (relativeCOSOrderedRawDetector_rejectWord21 S K i j n v hv).symm

#print axioms relativeCOSOrderedRawDetector_rightAbsorbContext21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
