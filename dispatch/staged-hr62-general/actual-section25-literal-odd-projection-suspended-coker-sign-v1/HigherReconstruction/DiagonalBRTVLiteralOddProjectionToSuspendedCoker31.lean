import HigherReconstruction.DiagonalBRTVLiteralSuspendCokerR31

/-! The original odd quotient projection read in the original suspended
even Coker coordinates. The literal signed lower matrix has already
been accounted for: the output representative carries no extra sign. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery PointRecovery.Morita
open PointRecovery.Morita.Z2
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) (Q : Z2.Factor (P k I) F)

def actualLiteralOddProjToSuspendedCokerR31 :
    (s.literalShiftFreeCoh31 Q).M →ₗ[R] (s.entryCok (Factor.literalSuspendFactor31 Q)).M :=
  ((literalSuspendCokerR31 s Q).symm.toLinearMap).comp (literalShiftProjR31 s Q)

theorem actualLiteralOddProjToSuspendedCokerR_mk31 (u : Q.size.part (P k I) (-1)) :
    actualLiteralOddProjToSuspendedCokerR31 s Q
        ((LinearMap.range (Factor.literalShiftScalar31 Q)).mkQ u) =
      (LinearMap.range (Factor.literalSuspendFactor31 Q).d₁).mkQ
        ((Factor.literalSuspendPart31 Q 0 (-1) (by decide)).symm u) := by
  change (literalSuspendCokerR31 s Q).symm
    (literalShiftProjR31 s Q ((LinearMap.range (Factor.literalShiftScalar31 Q)).mkQ u)) = _
  have hread :
      literalShiftProjR31 s Q ((LinearMap.range (Factor.literalShiftScalar31 Q)).mkQ u) =
        (LinearMap.range Q.d₀).mkQ u :=
    (literalShiftProjR_read31 s Q _).trans (Factor.literalShiftProj_mk31 Q u)
  apply (literalSuspendCokerR31 s Q).injective
  rw [LinearEquiv.apply_symm_apply, hread, literalSuspendCokerR_mk31,
    LinearEquiv.apply_symm_apply]

#print axioms actualLiteralOddProjToSuspendedCokerR_mk31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
