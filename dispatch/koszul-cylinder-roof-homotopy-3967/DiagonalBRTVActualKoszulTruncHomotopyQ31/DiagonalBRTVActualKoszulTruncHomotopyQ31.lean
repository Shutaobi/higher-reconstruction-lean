import HigherReconstruction.DiagonalBRTVActualKoszulTruncBoundedHomotopy31
import HigherReconstruction.DiagonalBRTVActualKoszulCylinderInterpolate31

/-! An actual strict degree −1 homotopy on a finite-term bounded-above
K roof gives equality of the literal truncated bounded legs in q31.
Both maps are the verified actual truncation factors; no abstract
replacement of the ordinary morphisms or of the derived category. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.NativeKoszulBoundedAbove31
open FormalDiagonalHessian DiagonalTower BoundedCoh CategoryTheory
open KoszulBounded31 (q31 nativeKoszul_homotopic_eq_after_q31)
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable (X : NativeKoszulBoundedAbove31 F) {Y : KoszulBounded31 F}

theorem truncateBoundedAbove_homotopy_equal_q31
    (f g : X.ToBounded (Y:=Y)) (η : X.NegativeToBounded31 (Y:=Y))
    (hD : ∀ i (x : X.D.X i), X.negativeDiff31 η i x = f.val.app i x - g.val.app i x)
    (hH : ∀ i (x : X.D.X i), η (target i (-1)) (X.h i x) =
      -Y.action.h (target i (-1)) (η i x))
    {a : ℤ} (ha : a ≤ Y.base.lower) :
    (q31 F).map (X.factorToBounded31 f ha) = (q31 F).map (X.factorToBounded31 g ha) :=
  nativeKoszul_homotopic_eq_after_q31 (X.factorToBounded31 f ha) (X.factorToBounded31 g ha)
    (X.factorNegative31 η ha) (X.factorNegative_homotopy_eq31 η f g hD ha)
    (X.factorNegative_anti_h31 η hH ha)

#print axioms truncateBoundedAbove_homotopy_equal_q31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.NativeKoszulBoundedAbove31
end
