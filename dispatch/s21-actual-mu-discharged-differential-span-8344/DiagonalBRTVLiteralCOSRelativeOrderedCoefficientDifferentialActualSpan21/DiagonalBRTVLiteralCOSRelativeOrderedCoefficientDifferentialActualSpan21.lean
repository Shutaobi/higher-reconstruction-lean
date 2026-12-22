import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOrderedCoefficientDifferentialSpan21
import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeProjectedRawDMuKernel21

/-! Feed zero preservation for the actual μ under the original raw
derivative to the already checked same-degree relation-span test.
No extra kernel or typed differential premise is introduced. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k K : Type} [Field k] [Field K] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T)

theorem relativeCOSOrderedCoefficientDifferential_actualSpan21 {m : Ops K S.labels.Label}
    (st : Objectwise S.matrixIncidence S.labels.degree S.unitLabel m)
    (i j : Slot.{0}) (n : ℤ) :
    relativeCOSOrderedKernelSpan21 S K i j n ≤
      (relativeCOSOrderedKernelSpan21 S K i j (n+1)).comap
        (relativeCOSOrderedCoefficientDifferential21 S m i j n) :=
  relativeCOSOrderedCoefficientDifferential_span_comap21 S m i j n
    (relativeProjectedRawD_muZero21 S st)

#print axioms relativeCOSOrderedCoefficientDifferential_actualSpan21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
