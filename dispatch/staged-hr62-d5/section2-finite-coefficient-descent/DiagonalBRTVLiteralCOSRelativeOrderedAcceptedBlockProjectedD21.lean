import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeProjectedEndpointD21
import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeRawBlockDifferentialDegree21
import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeRawMinimal21
import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeNormalIntegralImage21

/-! The actual derivative of a composable original nonempty block
has the same ordered corner and raises its exact degree by one.
The grading certificate is the same Objectwise table's transported
minimal package; the value keeps insertion minus signed splitting. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k K : Type} [Field k] [Field K] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T)

def relativeCOSOrderedAcceptedBlockProjectedD21 {m : Ops K S.labels.Label}
    (st : Objectwise S.matrixIncidence S.labels.degree S.unitLabel m)
    (i j : Slot.{0}) (n : ℤ) (b : NonemptyBlock21 (relativeRawDegreeIndex21 S))
    (hp : S.matrixIncidence.Path i j (relativeOldBlock21 S b))
    (hn : rawCobGeneratorWeight21 b = n) :
    ↥(relativeProjectedCorner21 S K i j ⊓ relativeNormalIntegralImage21 S K (n+1)) := by
  let v := relativeNormalBlockMk21 S K
    (rawCobDifferential21 (relativeRawOps21 S m) (bareBlock21 K b))
  refine ⟨v,⟨?_,?_⟩⟩
  · exact (relativeProjectedCorner_mem21 S K i j v).2
      (relativeProjectedRawD_oldBlock_endpoints21 S K st i j b hp)
  · have h := relativeRawIntegralPiece_dBlock21 S K (relativeRawOps_minimal21 S st) b
    rw [hn] at h
    exact relativeNormalIntegralImage_mk21 S K h

theorem relativeCOSOrderedAcceptedBlockProjectedD_siteSums21 {m : Ops K S.labels.Label}
    (st : Objectwise S.matrixIncidence S.labels.degree S.unitLabel m)
    (i j : Slot.{0}) (n : ℤ) (b : NonemptyBlock21 (relativeRawDegreeIndex21 S))
    (hp : S.matrixIncidence.Path i j (relativeOldBlock21 S b))
    (hn : rawCobGeneratorWeight21 b = n) :
    (relativeCOSOrderedAcceptedBlockProjectedD21 S st i j n b hp hn).val =
      ((insertionSites b.val).map (relativeProjectedInsertionAt21 S K m)).sum -
        ((splits b.val).map (relativeProjectedSplitAt21 S K)).sum := by
  have h := relativeProjectedRawD_siteSums21 S K m b.val
  rw [bareCobOneBlock21, dif_neg b.property] at h
  exact h

#print axioms relativeCOSOrderedAcceptedBlockProjectedD21
#print axioms relativeCOSOrderedAcceptedBlockProjectedD_siteSums21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
