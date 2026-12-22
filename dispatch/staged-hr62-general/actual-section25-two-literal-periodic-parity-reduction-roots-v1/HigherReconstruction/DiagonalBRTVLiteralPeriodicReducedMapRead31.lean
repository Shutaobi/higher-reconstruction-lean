import HigherReconstruction.DiagonalBRTVLiteralEvenCoh31

/-! The two raw periodic maps on the very same original R-free
reductions. They read on quotient generators as the original two
literal differentials without an additional suspension sign. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery PointRecovery.Morita
open PointRecovery.Morita.Z2
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) (Q : Z2.Factor (P k I) F)

def actualLiteralPeriodicReducedDZero31 :
    (s.actualLiteralEvenFreeCoh31 Q).M →ₗ[R] (s.literalShiftFreeCoh31 Q).M :=
  (literalShiftInclR31 s Q).comp (actualLiteralEvenProjR31 s Q)

def actualLiteralPeriodicReducedDOne31 :
    (s.literalShiftFreeCoh31 Q).M →ₗ[R] (s.actualLiteralEvenFreeCoh31 Q).M :=
  (actualLiteralEvenInclR31 s Q).comp (literalShiftProjR31 s Q)

theorem actualLiteralPeriodicReducedDZero_mk31 (x : Q.size.part (P k I) 0) :
    actualLiteralPeriodicReducedDZero31 s Q ((LinearMap.range (Factor.actualLiteralEvenScalar31 Q)).mkQ x) =
      (LinearMap.range (Factor.literalShiftScalar31 Q)).mkQ (Q.d₀ x) := by
  change literalShiftInclR31 s Q
    (actualLiteralEvenProjR31 s Q ((LinearMap.range (Factor.actualLiteralEvenScalar31 Q)).mkQ x)) = _
  rw [actualLiteralEvenProjR_mk31, literalShiftInclR_read31, Factor.literalShiftIncl_mk31]

theorem actualLiteralPeriodicReducedDOne_mk31 (x : Q.size.part (P k I) (-1)) :
    actualLiteralPeriodicReducedDOne31 s Q ((LinearMap.range (Factor.literalShiftScalar31 Q)).mkQ x) =
      (LinearMap.range (Factor.actualLiteralEvenScalar31 Q)).mkQ (Q.d₁ x) := by
  change actualLiteralEvenInclR31 s Q
    (literalShiftProjR31 s Q ((LinearMap.range (Factor.literalShiftScalar31 Q)).mkQ x)) = _
  rw [literalShiftProjR_read31, Factor.literalShiftProj_mk31, actualLiteralEvenInclR_mk31]

#print axioms actualLiteralPeriodicReducedDZero_mk31
#print axioms actualLiteralPeriodicReducedDOne_mk31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
