import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOrderedRawDetectorSandwichCon21
import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOrderedRawDetectorPureGeneratorData21
import Mathlib.Algebra.RingQuot

/-! Use the four actual constructors of Mathlib RingQuot.Rel on the
six-generator original presentation. The induction maintains the
whole sandwich relation, so multiplying either side is legitimate
even though the detector is not a ring homomorphism. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

theorem relativeCOSOrderedRawDetector_sandwichCon_ofRingQuotRel21 (i j : Slot.{0}) (n : ℤ)
    {x y : RawBlockAlgebra21 K (relativeRawDegreeIndex21 S)}
    (h : RingQuot.Rel (RelativeNormalBlockRel21 S K) x y) :
    relativeCOSOrderedRawDetector_sandwichCon21 S K i j n x y := by
  let C := relativeCOSOrderedRawDetector_sandwichCon21 S K i j n
  induction h with
  | of r => exact relativeCOSOrderedRawDetector_generatorFullContexts21 S K i j n r
  | add_left _ ih => exact C.add ih (C.refl _)
  | mul_left _ ih => exact C.mul ih (C.refl _)
  | mul_right _ ih => exact C.mul (C.refl _) ih

theorem relativeCOSOrderedRawDetector_eq_ofRingQuotRel21 (i j : Slot.{0}) (n : ℤ)
    {x y : RawBlockAlgebra21 K (relativeRawDegreeIndex21 S)}
    (h : RingQuot.Rel (RelativeNormalBlockRel21 S K) x y) :
    relativeCOSOrderedRawDetector21 S K i j n x = relativeCOSOrderedRawDetector21 S K i j n y := by
  have e : RelativeCOSOrderedRawDetectorSandwich21 S K i j n x y :=
    relativeCOSOrderedRawDetector_sandwichCon_ofRingQuotRel21 S K i j n h
  simpa only [one_mul, mul_one] using e 1 1

#print axioms relativeCOSOrderedRawDetector_sandwichCon_ofRingQuotRel21
#print axioms relativeCOSOrderedRawDetector_eq_ofRingQuotRel21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
