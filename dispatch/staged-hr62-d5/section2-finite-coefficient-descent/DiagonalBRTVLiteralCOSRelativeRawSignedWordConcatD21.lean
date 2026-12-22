import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOrderedRawRelationWordReads21
import HigherReconstruction.DiagonalBRTVLiteralCOSRawCobarDerivation21
import HigherReconstruction.DiagonalBRTVLiteralCOSRawCobarParity21

/-! Signed concatenation for the very same original raw words. The
sign uses the total raw degree of the entire left prefix, before any
corner projection or ordered quotient. The ordered lists stay in
their original order; in particular an empty list is only a raw unit. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k K : Type} [Field k] [Field K] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T)

theorem relativeCOSRawSignedWordDiff_append21 (m : Ops K S.labels.Label)
    (bs cs : List (NonemptyBlock21 (relativeRawDegreeIndex21 S))) :
    rawCobDifferential21 (relativeRawOps21 S m) (rawCobBlockWord21 K (bs ++ cs)) =
      rawCobDifferential21 (relativeRawOps21 S m) (rawCobBlockWord21 K bs) * rawCobBlockWord21 K cs +
        koszulSign K (rawCobBlockWeight21 bs) •
          (rawCobBlockWord21 K bs * rawCobDifferential21 (relativeRawOps21 S m) (rawCobBlockWord21 K cs)) := by
  rw [relativeCOSRawOrdinaryWord_append21 S K bs cs, rawCobDifferential_leibniz21,
    rawCobParity_onWord21, smul_mul_assoc]

#print axioms relativeCOSRawSignedWordDiff_append21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
