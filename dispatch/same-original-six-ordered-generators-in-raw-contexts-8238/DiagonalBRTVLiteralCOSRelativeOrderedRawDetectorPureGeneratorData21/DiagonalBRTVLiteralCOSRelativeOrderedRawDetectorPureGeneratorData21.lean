import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOrderedRawDetectorPureZeroRelations21
import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOrderedRawDetectorPureAbsorbRelations21

/-! Exhaust the six constructors of the actual original ordinary
normalization relation, using the exact detector sandwich lemmas.
The resulting equality concerns original generators and all raw
left/right multipliers, not the generated RingQuot congruence. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

theorem relativeCOSOrderedRawDetector_pureRelationData21 (i j : Slot.{0}) (n : ℤ) :
    RelativeCOSOrderedRawDetectorPureRelData21 S K i j n := by
  intro x y r
  cases r with
  | vertex a =>
    exact relativeCOSOrderedRawDetector_pureVertex21 S K i j a n
  | orthogonal a b hab =>
    exact relativeCOSOrderedRawDetector_pureOrthogonal21 S K i j a b n hab
  | left a z b hb =>
    exact relativeCOSOrderedRawDetector_pureLeft21 S K i j n b hb
  | right a z b hb =>
    exact relativeCOSOrderedRawDetector_pureRight21 S K i j n b hb
  | off b hb =>
    exact relativeCOSOrderedRawDetector_pureOff21 S K i j n b hb
  | high a b hu hl =>
    exact relativeCOSOrderedRawDetector_pureHigh21 S K i j a n b hu hl

theorem relativeCOSOrderedRawDetector_generatorFullContexts21 (i j : Slot.{0}) (n : ℤ)
    {x y : RawBlockAlgebra21 K (relativeRawDegreeIndex21 S)}
    (r : RelativeNormalBlockRel21 S K x y)
    (a b : RawBlockAlgebra21 K (relativeRawDegreeIndex21 S)) :
    relativeCOSOrderedRawDetector21 S K i j n (a * x * b) =
      relativeCOSOrderedRawDetector21 S K i j n (a * y * b) :=
  relativeCOSOrderedRawDetector_relFullContexts21 S K i j n
    (relativeCOSOrderedRawDetector_pureRelationData21 S K i j n) r a b

#print axioms relativeCOSOrderedRawDetector_pureRelationData21
#print axioms relativeCOSOrderedRawDetector_generatorFullContexts21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
