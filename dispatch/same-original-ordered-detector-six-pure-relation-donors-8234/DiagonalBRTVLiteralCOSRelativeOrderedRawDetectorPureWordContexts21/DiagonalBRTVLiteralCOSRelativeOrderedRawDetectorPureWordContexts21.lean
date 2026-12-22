import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOrderedRawDetectorBilinearContexts21
import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOrderedRawRelationWordReads21

/-! Exact rebracketing of an original pure sandwich against the same
raw detector, before any RingQuot congruence. These two adapters do
not assert a generator equality without its literal word proof. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

theorem relativeCOSOrderedRawDetector_pureContext_ofWords21 (i j : Slot.{0}) (n : ℤ)
    (u v : List (NonemptyBlock21 (relativeRawDegreeIndex21 S)))
    (h : ∀ pre post : List (NonemptyBlock21 (relativeRawDegreeIndex21 S)),
      relativeCOSOrderedRawDetector21 S K i j n (rawCobBlockWord21 K (pre ++ (u ++ post))) =
        relativeCOSOrderedRawDetector21 S K i j n (rawCobBlockWord21 K (pre ++ (v ++ post)))) :
    RelativeCOSOrderedRawDetectorPureContexts21 S K i j n
      (rawCobBlockWord21 K u) (rawCobBlockWord21 K v) := by
  intro pre post
  simpa only [relativeCOSRawOrdinaryWord_sandwich21 S K] using h pre post

theorem relativeCOSOrderedRawDetector_pureContext_zeroOfWord21 (i j : Slot.{0}) (n : ℤ)
    (u : List (NonemptyBlock21 (relativeRawDegreeIndex21 S)))
    (h : ∀ pre post : List (NonemptyBlock21 (relativeRawDegreeIndex21 S)),
      relativeCOSOrderedRawDetector21 S K i j n (rawCobBlockWord21 K (pre ++ (u ++ post))) = 0) :
    RelativeCOSOrderedRawDetectorPureContexts21 S K i j n (rawCobBlockWord21 K u) 0 := by
  intro pre post
  simpa only [relativeCOSRawOrdinaryWord_sandwich21 S K, mul_zero, zero_mul, map_zero] using h pre post

#print axioms relativeCOSOrderedRawDetector_pureContext_ofWords21
#print axioms relativeCOSOrderedRawDetector_pureContext_zeroOfWord21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
