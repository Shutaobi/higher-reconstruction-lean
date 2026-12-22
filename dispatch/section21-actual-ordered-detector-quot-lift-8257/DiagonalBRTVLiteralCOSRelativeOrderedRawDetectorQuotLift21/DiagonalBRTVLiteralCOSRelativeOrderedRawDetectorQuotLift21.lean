import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOrderedRawDetectorRingQuotRel21
import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeNormalBlockMkRepresentative21

/-! Descent of the actual ordered raw detector as a function on the
actual original RingQuot. The native public toQuot supplies the fixed
Quot carrier, and the checked relation equality supplies Quot.lift.
No ring-hom or scalar-unit assumption is made on the detector. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

def relativeCOSOrderedRawDetector_liftOnRelQuot21 (i j : Slot.{0}) (n : ℤ) :
    Quot (RingQuot.Rel (RelativeNormalBlockRel21 S K)) →
      RelativeCOSOrderedWordQuotient21 S K i j n :=
  Quot.lift (fun x => relativeCOSOrderedRawDetector21 S K i j n x)
    (fun _ _ h => relativeCOSOrderedRawDetector_eq_ofRingQuotRel21 S K i j n h)

def relativeCOSOrderedRawDetector_quotLift21 (i j : Slot.{0}) (n : ℤ)
    (z : RelativeNormalBlockAlgebra21 S K) : RelativeCOSOrderedWordQuotient21 S K i j n :=
  relativeCOSOrderedRawDetector_liftOnRelQuot21 S K i j n z.toQuot

theorem relativeCOSOrderedRawDetector_quotLift_raw21 (i j : Slot.{0}) (n : ℤ)
    (x : RawBlockAlgebra21 K (relativeRawDegreeIndex21 S)) :
    relativeCOSOrderedRawDetector_quotLift21 S K i j n
        (⟨Quot.mk (RingQuot.Rel (RelativeNormalBlockRel21 S K)) x⟩ :
          RelativeNormalBlockAlgebra21 S K) =
      relativeCOSOrderedRawDetector21 S K i j n x :=
  rfl

theorem relativeCOSOrderedRawDetector_quotLift_mk21 (i j : Slot.{0}) (n : ℤ)
    (x : RawBlockAlgebra21 K (relativeRawDegreeIndex21 S)) :
    relativeCOSOrderedRawDetector_quotLift21 S K i j n (relativeNormalBlockMk21 S K x) =
      relativeCOSOrderedRawDetector21 S K i j n x := by
  calc
    _ = relativeCOSOrderedRawDetector_liftOnRelQuot21 S K i j n
        (Quot.mk (RingQuot.Rel (RelativeNormalBlockRel21 S K)) x) :=
      congrArg (relativeCOSOrderedRawDetector_liftOnRelQuot21 S K i j n)
        (relativeNormalBlockMk_toQuot21 S K x)
    _ = _ := rfl

#print axioms relativeCOSOrderedRawDetector_liftOnRelQuot21
#print axioms relativeCOSOrderedRawDetector_quotLift21
#print axioms relativeCOSOrderedRawDetector_quotLift_raw21
#print axioms relativeCOSOrderedRawDetector_quotLift_mk21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
