import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOrderedQuotientDifferential21
import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOrderedReadBackSurjective21

/-! Read the descended ordered coefficient differential into the
same grade n+1 corner once its actual raw derivative is represented
there. This is the use of the checked same detector right inverse,
not an assumption that derivative values inhabit every corner. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k K : Type} [Field k] [Field K] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T)

theorem relativeCOSOrderedQuotientDifferential_readBack_ofMuVal21 {m : Ops K S.labels.Label}
    (st : Objectwise S.matrixIncidence S.labels.degree S.unitLabel m)
    (i j : Slot.{0}) (n : ℤ) (v : relativeOrderedPositiveWordSupport21 S K i j n)
    (z : ↥(relativeProjectedCorner21 S K i j ⊓ relativeNormalIntegralImage21 S K (n+1)))
    (h : z.val = relativeNormalBlockMk21 S K (rawCobDifferential21 (relativeRawOps21 S m)
      ((rawCobWordCoordinates21 K (relativeRawDegreeIndex21 S)).symm v.val))) :
    relativeCOSOrderedQuotientReadBack21 S K i j (n+1)
        (relativeCOSOrderedQuotientDifferential21 S st i j n
          ((relativeCOSOrderedKernelSpan21 S K i j n).mkQ v)) = z := by
  rw [relativeCOSOrderedQuotientDifferential_mk_muRead21 S st i j n v, ← h]
  exact relativeCOSOrderedQuotientReadBack_rightInverse21 S K i j (n+1) z

#print axioms relativeCOSOrderedQuotientDifferential_readBack_ofMuVal21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
