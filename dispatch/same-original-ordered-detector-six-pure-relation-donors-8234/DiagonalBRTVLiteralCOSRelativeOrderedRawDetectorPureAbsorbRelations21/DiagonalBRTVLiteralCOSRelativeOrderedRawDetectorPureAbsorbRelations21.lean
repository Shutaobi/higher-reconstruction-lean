import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOrderedRawDetectorPureWordContexts21
import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOrderedRawDetectorLeftAbsorb21
import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOrderedRawDetectorRightAbsorb21

/-! The original left, right, and local idempotent generators in exact
pure raw sandwiches. Only the two literally ordered lists are matched
to the retained block, using the already checked detector formulas. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

theorem relativeCOSOrderedRawDetector_pureLeft21 (i j : Slot.{0}) (n : ℤ) {a z : Slot.{0}}
    (b : NonemptyBlock21 (relativeRawDegreeIndex21 S))
    (hb : S.matrixIncidence.Path a z (relativeOldBlock21 S b)) :
    RelativeCOSOrderedRawDetectorPureContexts21 S K i j n
      (bareCobOneBlock21 K [relativeRawUnitLetter21 S a] * bareBlock21 K b) (bareBlock21 K b) := by
  have h := relativeCOSOrderedRawDetector_pureContext_ofWords21 S K i j n
    [relativeCOSLocalUnitBlock21 S a,b] [b] (fun pre post =>
      relativeCOSOrderedRawDetector_leftAbsorbContext21 S K (i:=i) (j:=j) n pre post b hb)
  simpa only [relativeCOSRawOrdinaryWord_pair21 S K, relativeCOSRawOrdinaryWord_single21 S K,
    relativeCOSRawOrdinaryUnit_bareBlock21 S K] using h

theorem relativeCOSOrderedRawDetector_pureRight21 (i j : Slot.{0}) (n : ℤ) {a z : Slot.{0}}
    (b : NonemptyBlock21 (relativeRawDegreeIndex21 S))
    (hb : S.matrixIncidence.Path a z (relativeOldBlock21 S b)) :
    RelativeCOSOrderedRawDetectorPureContexts21 S K i j n
      (bareBlock21 K b * bareCobOneBlock21 K [relativeRawUnitLetter21 S z]) (bareBlock21 K b) := by
  have h := relativeCOSOrderedRawDetector_pureContext_ofWords21 S K i j n
    [b,relativeCOSLocalUnitBlock21 S z] [b] (fun pre post =>
      relativeCOSOrderedRawDetector_rightAbsorbContext21 S K (i:=i) (j:=j) n pre post b hb)
  simpa only [relativeCOSRawOrdinaryWord_pair21 S K, relativeCOSRawOrdinaryWord_single21 S K,
    relativeCOSRawOrdinaryUnit_bareBlock21 S K] using h

theorem relativeCOSOrderedRawDetector_pureVertex21 (i j a : Slot.{0}) (n : ℤ) :
    RelativeCOSOrderedRawDetectorPureContexts21 S K i j n
      (bareCobOneBlock21 K [relativeRawUnitLetter21 S a] *
        bareCobOneBlock21 K [relativeRawUnitLetter21 S a])
      (bareCobOneBlock21 K [relativeRawUnitLetter21 S a]) := by
  have h := relativeCOSOrderedRawDetector_pureContext_ofWords21 S K i j n
    [relativeCOSLocalUnitBlock21 S a,relativeCOSLocalUnitBlock21 S a] [relativeCOSLocalUnitBlock21 S a]
    (fun pre post => relativeCOSOrderedRawDetector_vertexContext21 S K i j a n pre post)
  simpa only [relativeCOSRawOrdinaryWord_pair21 S K, relativeCOSRawOrdinaryWord_single21 S K,
    relativeCOSRawOrdinaryUnit_bareBlock21 S K] using h

#print axioms relativeCOSOrderedRawDetector_pureLeft21
#print axioms relativeCOSOrderedRawDetector_pureRight21
#print axioms relativeCOSOrderedRawDetector_pureVertex21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
