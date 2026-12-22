import HigherReconstruction.DiagonalBRTVPointLaurentCoefficient21
import HigherReconstruction.DiagonalBRTVActualKoszulLiteralCoefficientEnd21

/-! The exact re-fold equality of the original literal Koszul point.
The coefficientwise factor with its original shape is literally the
folded point of the coefficientwise changed tuple. No quasi-equivalence
or invariance under changing a separate period is assumed. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
universe u
variable {A : Type u} [CommRing A] {f : A}

theorem factor_eq_of_shape_and_entries21 {q r : Factor A f}
    (hShape : q.size = r.size) (hD : HEq q.D r.D) : q = r := by
  cases q with
  | mk s M hM sqM =>
    cases r with
    | mk t N hN sqN =>
      cases hShape
      cases (eq_of_heq hD)
      rfl

#print axioms factor_eq_of_shape_and_entries21
end HigherReconstruction.PointRecovery.Morita.Z2

namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open MvPowerSeries FormalDiagonalHessian DiagonalMixed DiagonalPoint
  DiagonalExterior DiagonalOrdinary PointRecovery PointRecovery.Morita
universe u
variable {k l I : Type u} [Field k] [Field l] [Fintype I]
variable {F : P k I} {b : I → P k I}

theorem literalKoszulCoefficientPointRefold21
    (g : P k I →+* P l I) (hX : ∀ i : I, g (X i) = X i)
    (hb : Splits F b) :
    LiteralKoszulCoefficientPointSetup21 hb g (pointSplits_coefficient21 g hX hb) := by
  change ULift.up (Z2.coefficientFactor21 g (Z2.fold (PointRecovery.point hb))) =
    ULift.up (Z2.fold (PointRecovery.point (pointSplits_coefficient21 g hX hb)))
  apply congrArg ULift.up
  apply Z2.factor_eq_of_shape_and_entries21 rfl
  apply heq_of_eq
  ext i j
  change g ((Z2.fold (PointRecovery.point hb)).D i j) =
    (Z2.fold (PointRecovery.point (pointSplits_coefficient21 g hX hb))).D i j
  exact (pointFold_D_coefficient21 g hX hb i j).symm

#print axioms literalKoszulCoefficientPointRefold21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
