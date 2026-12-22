import HigherReconstruction.DiagonalBRTVLiteralEvenCoh31
import HigherReconstruction.DiagonalBRTVLiteralEvenFreeSuspendedOdd31
import HigherReconstruction.DiagonalBRTVLiteralOddFibreFree31

/-! Exact original R-linear coordinates of the even free reduction,
obtained from the same suspended odd labels through the actual Φ/F
quotient; the middle coherent object is not replaced. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery PointRecovery.Morita
open PointRecovery.Morita.Z2
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) (Q : Z2.Factor (P k I) F)

def actualLiteralEvenFromSuspendOddR31 :
    (s.literalShiftFreeCoh31 (Factor.literalSuspendFactor31 Q)).M ≃ₗ[R]
      (s.actualLiteralEvenFreeCoh31 Q).M :=
  LinearEquiv.ofBijective
    (s.descendMap (Factor.literalShiftFree_killed31 (Factor.literalSuspendFactor31 Q))
      (Factor.actualLiteralEvenFree_killed31 Q) (Factor.actualLiteralEvenFromSuspendOdd31 Q))
    (Factor.actualLiteralEvenFromSuspendOdd_bijective31 Q)

theorem actualLiteralEvenFromSuspendOddR_mk31
    (x : (Factor.literalSuspendFactor31 Q).size.part (P k I) (-1)) :
    actualLiteralEvenFromSuspendOddR31 s Q
        ((LinearMap.range (Factor.literalShiftScalar31 (Factor.literalSuspendFactor31 Q))).mkQ x) =
      (LinearMap.range (Factor.actualLiteralEvenScalar31 Q)).mkQ
        (Factor.literalSuspendPart31 Q (-1) 0 (by decide) x) :=
  Factor.actualLiteralEvenFromSuspendOdd_mk31 Q x

theorem actualLiteralEvenFreeCoh_free31 : Module.Free R (s.actualLiteralEvenFreeCoh31 Q).M := by
  classical
  let L : Z2.Label F := ULift.up (Factor.literalSuspendFactor31 Q)
  let e : (s.literalOddFibreCoh31 L).M ≃ₗ[R] (s.actualLiteralEvenFreeCoh31 Q).M :=
    actualLiteralEvenFromSuspendOddR31 s Q
  let c := (literalOddFibreIso31 s L).symm.trans e
  exact Module.Free.of_basis ((Pi.basisFun R (OddFibreIndex31 L)).map c)

#print axioms actualLiteralEvenFromSuspendOddR_mk31
#print axioms actualLiteralEvenFreeCoh_free31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
