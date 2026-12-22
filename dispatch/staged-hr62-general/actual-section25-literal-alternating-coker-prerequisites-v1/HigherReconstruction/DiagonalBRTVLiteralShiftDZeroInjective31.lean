import HigherReconstruction.DiagonalBRTVLiteralFactorEntryCokPresentation31

/-! Injectivity of the original even-to-odd matrix column, by the other
literal curvature identity and cancellation by the same hypersurface
equation on each original coefficient. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}

theorem actualLiteralShiftDZeroInjective_of_affine31 (a : Affine F)
    (Q : Z2.Factor (P k I) F) : Function.Injective Q.d₀ := by
  intro x y h
  have hf : F • x = F • y :=
    (Q.even x).symm.trans ((congrArg Q.d₁ h).trans (Q.even y))
  apply Subtype.ext
  funext i
  exact a.nonzerodivisor (congrArg (fun z : Q.size.part (P k I) 0 => z.val i) hf)

#print axioms actualLiteralShiftDZeroInjective_of_affine31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
