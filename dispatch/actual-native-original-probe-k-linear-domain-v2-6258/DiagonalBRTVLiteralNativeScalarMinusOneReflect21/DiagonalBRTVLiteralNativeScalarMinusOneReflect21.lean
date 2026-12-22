import HigherReconstruction.DiagonalBRTVLiteralNativeScalarChartRead21
import HigherReconstruction.DiagonalBRTVTableDegreeMinusOneBoundary21

/-! Reflect precisely the given signed literal degree −1 witness
through the inverse of the actual homogeneous chart isomorphism.
Its degree-zero right hand side is the very native scalar read. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open Characteristic.Upper (Ar H idP)
open DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
open FormalDiagonalHessian DiagonalEnriched DiagonalDGA DiagonalRect
universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A]

theorem literalNativeScalarMinusOne_reflect21 (φ : k →+* A) (F a : A) (Q : Label F)
    (h : (literal φ F).dg.DegreeMinusOneBoundary21 Q
      ((literalNativeStrictScalar21 φ F a).z Q).val) :
    ∃ u : Ar (castProbe Q) (castProbe Q) (-1),
      (H (castProbe Q) (castProbe Q)).d (-1) u = a • idP (castProbe Q) := by
  let V := castProbe Q
  let D := (literal φ F).dg
  let J (n : ℤ) : ((modelCat φ F).dg.hom Q Q).X n ≃ₗ[k] (D.hom Q Q).X n :=
    (chart φ F).e Q Q n
  obtain ⟨w,hw⟩ := h
  let u : Ar V V (-1) := (J (-1)).symm w
  have hJ : J (-1) u = w := (J (-1)).apply_symm_apply w
  have hcomm : (D.hom Q Q).d (-1) (J (-1) u) = J 0 ((H V V).d (-1) u) :=
    (chart φ F).on_d u
  have hread : ((literalNativeStrictScalar21 φ F a).z Q).val = J 0 (a • idP V) :=
    literalNativeStrictScalar_chartModelId21 φ F a Q
  refine ⟨u,(J 0).injective ?_⟩
  calc
    _ = (D.hom Q Q).d (-1) (J (-1) u) := hcomm.symm
    _ = (D.hom Q Q).d (-1) w := congrArg ((D.hom Q Q).d (-1)) hJ
    _ = ((literalNativeStrictScalar21 φ F a).z Q).val := hw
    _ = _ := hread

#print axioms literalNativeScalarMinusOne_reflect21
end HigherReconstruction.PointRecovery.Morita.Z2
end
