import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOrderedReadBackRelations21
import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeRawIntegralRelations21
import HigherReconstruction.LQProof

/-! Pure matching of the original local unit at a genuinely
composable cut. These proofs use only the old marked singleton and its
checked integer weight, not the detector, global unit or differential. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T)

theorem relativeCOSLocalUnitBlock_path21 (t : Slot.{0}) :
    S.matrixIncidence.Path t t (relativeOldBlock21 S (relativeCOSLocalUnitBlock21 S t)) := by
  change S.matrixIncidence.Path t t
    ([relativeRawUnitLetter21 S t].map (relativeRawLabelEquiv21 S).symm)
  simp only [List.map_cons, List.map_nil, relativeRawUnitLetter21, Equiv.symm_apply_apply]
  exact .cons rfl rfl (.nil _)

theorem relativeCOSLocalUnitContext_weight21 (t : Slot.{0})
    (pre post : List (NonemptyBlock21 (relativeRawDegreeIndex21 S))) :
    rawCobBlockWeight21 (pre ++ (relativeCOSLocalUnitBlock21 S t :: post)) =
      rawCobBlockWeight21 (pre ++ post) := by
  have hu : degree (susp (relativeRawDegreeIndex21 S)) (relativeCOSLocalUnitBlock21 S t).val + 1 = 0 :=
    relativeRawUnitWeight21 S t
  simp only [rawCobBlockWeight21, List.map_append, List.sum_append, List.map_cons,
    List.sum_cons, hu, zero_add]

theorem relativeCOSLocalUnitContext_paths21 {i t j : Slot.{0}}
    (pre post : List (NonemptyBlock21 (relativeRawDegreeIndex21 S)))
    (hpre : S.matrixIncidence.Path i t ((pre.map (relativeOldBlock21 S)).flatten))
    (hpost : S.matrixIncidence.Path t j ((post.map (relativeOldBlock21 S)).flatten)) :
    S.matrixIncidence.Path i j
        (((pre ++ (relativeCOSLocalUnitBlock21 S t :: post)).map (relativeOldBlock21 S)).flatten) ∧
      S.matrixIncidence.Path i j (((pre ++ post).map (relativeOldBlock21 S)).flatten) := by
  constructor
  · simpa only [List.map_append, List.flatten_append, List.map_cons, List.flatten_cons] using
      FiniteTw.path_join hpre (FiniteTw.path_join (relativeCOSLocalUnitBlock_path21 S t) hpost)
  · simpa only [List.map_append, List.flatten_append] using FiniteTw.path_join hpre hpost

#print axioms relativeCOSLocalUnitBlock_path21
#print axioms relativeCOSLocalUnitContext_weight21
#print axioms relativeCOSLocalUnitContext_paths21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
