import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOrderedRawDetectorRingQuotRel21

/-! The actual generated RingCon of the original RingQuot
is the existing EqvGen of the same one-step relation. It is
contained in the sandwich congruence; no new quotient is taken. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

theorem relativeCOSOrderedRawDetector_sandwichCon_ofRingQuotCon21 (i j : Slot.{0}) (n : ℤ)
    {x y : RawBlockAlgebra21 K (relativeRawDegreeIndex21 S)}
    (h : RingQuot.ringCon (RelativeNormalBlockRel21 S K) x y) :
    relativeCOSOrderedRawDetector_sandwichCon21 S K i j n x y := by
  let C := relativeCOSOrderedRawDetector_sandwichCon21 S K i j n
  change Relation.EqvGen (RingQuot.Rel (RelativeNormalBlockRel21 S K)) x y at h
  induction h with
  | rel _ _ h => exact relativeCOSOrderedRawDetector_sandwichCon_ofRingQuotRel21 S K i j n h
  | refl => exact C.refl _
  | symm _ _ _ ih => exact C.symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact C.trans ih₁ ih₂

#print axioms relativeCOSOrderedRawDetector_sandwichCon_ofRingQuotCon21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
