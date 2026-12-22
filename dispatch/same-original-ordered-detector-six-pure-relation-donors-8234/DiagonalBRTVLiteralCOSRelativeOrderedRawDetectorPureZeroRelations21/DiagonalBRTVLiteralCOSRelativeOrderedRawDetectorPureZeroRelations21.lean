import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOrderedRawDetectorPureWordContexts21
import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOrderedRawDetectorOrthogonal21

/-! The three zero-valued original relation constructors in actual
raw sandwiches. Each left-hand block word is the literal input
to the same detector; its right endpoint is raw zero. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

theorem relativeCOSOrderedRawDetector_pureOff21 (i j : Slot.{0}) (n : ℤ)
    (b : NonemptyBlock21 (relativeRawDegreeIndex21 S))
    (hoff : ¬∃ x y, S.matrixIncidence.Path x y (relativeOldBlock21 S b)) :
    RelativeCOSOrderedRawDetectorPureContexts21 S K i j n (bareBlock21 K b) 0 := by
  have h := relativeCOSOrderedRawDetector_pureContext_zeroOfWord21 S K i j n [b]
    (fun pre post => relativeCOSOrderedRawDetector_offContext21 S K i j n pre post b hoff)
  simpa only [relativeCOSRawOrdinaryWord_single21 S K] using h

theorem relativeCOSOrderedRawDetector_pureHigh21 (i j a : Slot.{0}) (n : ℤ)
    (b : NonemptyBlock21 (relativeRawDegreeIndex21 S))
    (hu : relativeRawUnitLetter21 S a ∈ b.val) (hl : 2 ≤ b.val.length) :
    RelativeCOSOrderedRawDetectorPureContexts21 S K i j n (bareBlock21 K b) 0 := by
  have h := relativeCOSOrderedRawDetector_pureContext_zeroOfWord21 S K i j n [b]
    (fun pre post => relativeCOSOrderedRawDetector_highContext21 S K i j n pre post a b hu hl)
  simpa only [relativeCOSRawOrdinaryWord_single21 S K] using h

theorem relativeCOSOrderedRawDetector_pureOrthogonal21 (i j a b : Slot.{0}) (n : ℤ) (hab : a ≠ b) :
    RelativeCOSOrderedRawDetectorPureContexts21 S K i j n
      (bareCobOneBlock21 K [relativeRawUnitLetter21 S a] *
        bareCobOneBlock21 K [relativeRawUnitLetter21 S b]) 0 := by
  have h := relativeCOSOrderedRawDetector_pureContext_zeroOfWord21 S K i j n
    [relativeCOSLocalUnitBlock21 S a, relativeCOSLocalUnitBlock21 S b]
    (fun pre post => relativeCOSOrderedRawDetector_orthogonalContext21 S K i j a b n pre post hab)
  simpa only [relativeCOSRawOrdinaryWord_pair21 S K, relativeCOSRawOrdinaryUnit_bareBlock21 S K] using h

#print axioms relativeCOSOrderedRawDetector_pureOff21
#print axioms relativeCOSOrderedRawDetector_pureHigh21
#print axioms relativeCOSOrderedRawDetector_pureOrthogonal21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
