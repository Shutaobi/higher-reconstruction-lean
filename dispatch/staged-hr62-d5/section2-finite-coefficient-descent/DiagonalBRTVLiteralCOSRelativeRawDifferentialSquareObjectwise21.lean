import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeRawMinimal21
import HigherReconstruction.DiagonalBRTVLiteralCOSRawCobarFreeSquare21

/-! The raw signed differential on the actual selected ordered table is
square-zero on the entire original free algebra. The verified free-algebra
argument is applied to the transported original Objectwise minimal
operations, not to an independently chosen minimal model and not merely
to one weight or to the relative quotient. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k K : Type} [Field k] [Field K] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) {m : Ops K S.labels.Label}

theorem relativeRawDifferential_square_ofObjectwise21
    (st : Objectwise S.matrixIncidence S.labels.degree S.unitLabel m) :
    (rawCobDifferential21 (relativeRawOps21 S m)).comp
      (rawCobDifferential21 (relativeRawOps21 S m)) = 0 :=
  rawCobDifferential_square21 (relativeRawOps21 S m) (relativeRawOps_minimal21 S st)

#print axioms relativeRawDifferential_square_ofObjectwise21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
