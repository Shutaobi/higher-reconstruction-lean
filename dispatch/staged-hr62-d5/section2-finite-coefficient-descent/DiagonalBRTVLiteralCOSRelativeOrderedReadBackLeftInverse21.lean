import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOrderedRawDetectorQuotLift21
import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOrderedQuotientReadBack21

/-! The detector descended to the original ordinary quotient gives
a left inverse to the same fixed ordered readback. The only choice
of representative is the already existing submodule mkQ surjection.
No generation of the target corner is assumed. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

theorem relativeCOSOrderedQuotientReadBack_leftInverse21 (i j : Slot.{0}) (n : ℤ) :
    Function.LeftInverse
      (fun z : ↥(relativeProjectedCorner21 S K i j ⊓ relativeNormalIntegralImage21 S K n) =>
        relativeCOSOrderedRawDetector_quotLift21 S K i j n z.val)
      (relativeCOSOrderedQuotientReadBack21 S K i j n) := by
  intro q
  let P := relativeCOSOrderedKernelSpan21 S K i j n
  obtain ⟨v,rfl⟩ := Submodule.mkQ_surjective P q
  let G := relativeCOSOrderedRawDetector_quotLift21 S K i j n
  let e := rawCobWordCoordinates21 K (relativeRawDegreeIndex21 S)
  have hφ := relativeCOSOrderedQuotientReadBack_mk21 S K i j n v
  have hv : (relativeCOSOrderedPositiveReadBack21 S K i j n v).val =
      relativeOrderedPositiveWordCoeff21 S K i j n v := rfl
  have hμ : (relativeCOSOrderedPositiveReadBack21 S K i j n v).val =
      relativeNormalBlockMk21 S K (e.symm v.val) :=
    hv.trans (relativeOrderedPositiveWordCoeff_raw21 S K i j n v)
  calc
    G (relativeCOSOrderedQuotientReadBack21 S K i j n (P.mkQ v)).val =
        G (relativeCOSOrderedPositiveReadBack21 S K i j n v).val :=
      congrArg (fun z : ↥(relativeProjectedCorner21 S K i j ⊓ relativeNormalIntegralImage21 S K n) =>
        G z.val) hφ
    _ = G (relativeNormalBlockMk21 S K (e.symm v.val)) := congrArg G hμ
    _ = relativeCOSOrderedRawDetector21 S K i j n (e.symm v.val) :=
      relativeCOSOrderedRawDetector_quotLift_mk21 S K i j n (e.symm v.val)
    _ = P.mkQ v := relativeCOSOrderedRawDetector_supported21 S K i j n v

theorem relativeCOSOrderedQuotientReadBack_injective21 (i j : Slot.{0}) (n : ℤ) :
    Function.Injective (relativeCOSOrderedQuotientReadBack21 S K i j n) :=
  (relativeCOSOrderedQuotientReadBack_leftInverse21 S K i j n).injective

#print axioms relativeCOSOrderedQuotientReadBack_leftInverse21
#print axioms relativeCOSOrderedQuotientReadBack_injective21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
