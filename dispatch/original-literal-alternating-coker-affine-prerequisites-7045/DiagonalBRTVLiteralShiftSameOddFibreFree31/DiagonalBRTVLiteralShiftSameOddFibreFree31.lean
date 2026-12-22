import HigherReconstruction.DiagonalBRTVLiteralShiftCoh31
import HigherReconstruction.DiagonalBRTVLiteralOddFibreFree31

/-! Read the strictly older actual odd-parity freeness on the identical
quotient, not through a new finite-free replacement. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery PointRecovery.Morita
open PointRecovery.Morita.Z2
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}

theorem actualLiteralShiftScalarRange_sameOdd31 (Q : Z2.Factor (P k I) F) :
    LinearMap.range (Factor.literalShiftScalar31 Q) =
      Z2.oddEquationRange31 (ULift.up Q : Z2.Label F) := rfl

theorem actualLiteralShiftFreeCoh_free_of_sameOdd31 (s : Fibre k R F)
    (Q : Z2.Factor (P k I) F) :
    Module.Free R (s.literalShiftFreeCoh31 Q).M := by
  let L : Z2.Label F := ULift.up Q
  change Module.Free R (s.literalOddFibreCoh31 L).M
  exact literalOddFibre_free31 s L

#print axioms actualLiteralShiftScalarRange_sameOdd31
#print axioms actualLiteralShiftFreeCoh_free_of_sameOdd31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
