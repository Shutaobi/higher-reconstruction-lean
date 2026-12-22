import HigherReconstruction.DiagonalBRTVActualKoszulCohsQ1NativeRConeDisplay31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstProjectiveInNumeratorCone31
import HigherReconstruction.DiagonalBRTVConeOverClassWrappedArrowIso31

/-! Actual wrapped Q₁ ordinary homs throughout the cone readback:
use exactly the telescope of the native R derived display. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
variable (Q₁ : ActualKoszulCohsFirstDrinfeldLiftModel31 F)
variable (a : Affine F)
variable (h₁ : (actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q₁).IsLocalization
  (actualKoszulCohsHZeroQuasi31 F))
set_option maxRecDepth 4300

theorem actualKoszulCohsQ1NativeRConeDisplay_representsWrapped31
    {X Y : Table.OriginalHZeroObj31 Q₁.dg} {f : X ⟶ Y}
    (w : ActualKoszulCohsQ1NativeRConeDisplay31 s Q₁ a h₁ f) :
    Q₁.dg.ConeOverClass31 (X:=X.val) (Y:=Y.val) f
      (nativeKoszulProjectiveArrowCone31 w.resolved) :=
  Table.coneOverClass_of_wrappedArrowIso31 (L:=Q₁.dg) w.originalArrow
    (actualKoszulCohsFirstProjectiveIn_numeratorCone31 Q₁ w.resolved.arrow)

#print axioms actualKoszulCohsQ1NativeRConeDisplay_representsWrapped31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
