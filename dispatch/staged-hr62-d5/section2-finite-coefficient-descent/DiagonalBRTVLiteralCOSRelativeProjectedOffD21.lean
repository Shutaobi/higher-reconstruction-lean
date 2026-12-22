import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeProjectedInsertionOff21
import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeProjectedSplitOff21
import HigherReconstruction.DiagonalBRTVLiteralCOSRawCobarOneBlockDifferential21

/-! The off-block generator of the ordinary relative quotient is
preserved by the original raw differential. Other generators of the
quotient are not addressed in this theorem. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

theorem relativeProjected_offBlockRawD21 {m : Ops K S.labels.Label}
    (st : Objectwise S.matrixIncidence S.labels.degree S.unitLabel m)
    (w : List (Sigma (relativeRawDegreeIndex21 S)))
    (h : ¬ ∃ i j, S.matrixIncidence.Path i j (w.map (relativeRawLabelEquiv21 S).symm)) :
    relativeNormalBlockMk21 S K
      (rawCobDifferential21 (relativeRawOps21 S m) (bareCobOneBlock21 K w)) = 0 := by
  rw [← bareCobOneBlockLinear_word21, rawCobDifferential_oneBlock_word21, map_sub,
    relativeProjected_rawInsertion_off21 S K st w h, relativeProjected_rawSplit_off21 S K w h, sub_self]

#print axioms relativeProjected_offBlockRawD21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
