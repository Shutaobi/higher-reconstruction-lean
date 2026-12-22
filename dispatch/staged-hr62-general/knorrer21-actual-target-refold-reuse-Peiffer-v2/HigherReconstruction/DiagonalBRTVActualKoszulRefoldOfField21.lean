import HigherReconstruction.DiagonalBRTVPointFoldFieldCoefficient21
import HigherReconstruction.DiagonalBRTVLiteralCoefficientMatrix21

/-! The literal coefficient-changed finite factor is the re-fold of
the actual closed-point probe with the exact changed tuple. Shape and
odd matrix are retained, with no additional model or basis choice. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
universe u
variable {A : Type u} [CommRing A] {f : A}

theorem factor_eq_of_shape_of_D21 {q r : Factor A f}
    (hShape : q.size = r.size) (hD : HEq q.D r.D) : q = r := by
  cases q with
  | mk s M hM sqM =>
    cases r with
    | mk t N hN sqN =>
      cases hShape
      cases (eq_of_heq hD)
      rfl

#print axioms factor_eq_of_shape_of_D21
end HigherReconstruction.PointRecovery.Morita.Z2

namespace HigherReconstruction.ContactDescent.Small
open MvPowerSeries FormalDiagonalHessian DiagonalMixed DiagonalPoint
  PointRecovery PointRecovery.Morita
universe u v w
variable {k : Type u} {l : Type v} {I : Type w} [Field k] [Field l] [Fintype I]
variable {F : P k I} {b : I → P k I}

theorem literalKoszulPointRefoldOfField21 (ι : k →+* l) (hb : Splits F b) :
    Z2.coefficientLabel21 (MvPowerSeries.map ι)
      (ULift.up (Z2.fold (PointRecovery.point hb))) =
    ULift.up (Z2.fold (PointRecovery.point ((split_iff ι F b).mpr hb))) := by
  change ULift.up
    (Z2.coefficientFactor21 (MvPowerSeries.map ι) (Z2.fold (PointRecovery.point hb))) =
    ULift.up (Z2.fold (PointRecovery.point ((split_iff ι F b).mpr hb)))
  apply congrArg ULift.up
  apply Z2.factor_eq_of_shape_of_D21 rfl
  apply heq_of_eq
  ext i j
  change MvPowerSeries.map ι ((Z2.fold (PointRecovery.point hb)).D i j) =
    (Z2.fold (PointRecovery.point ((split_iff ι F b).mpr hb))).D i j
  exact (literalPointFoldD_coefficientEntry21 ι hb i j).symm

#print axioms literalKoszulPointRefoldOfField21
end HigherReconstruction.ContactDescent.Small
end
