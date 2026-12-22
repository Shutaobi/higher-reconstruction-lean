import HigherReconstruction.DiagonalBRTVActualKoszulCohsQ1NativeRConeDisplay31
import HigherReconstruction.DiagonalBRTVConeOverClassFunctorArrowDisplay31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstDrinfeldLiftStrictDirectNumeratorCone31

/-! The actual R-derived display represents a cone over the original
Q₁ arrow. The reduction replaces the whole verified ordinary
numerator functor, rather than elaborating a pair of reduced maps. -/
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

theorem actualKoszulCohsQ1NativeRConeDisplay_represents31
    {A B : actualKoszulFiniteProjectiveObj31 F} (f : Q₁.dg.Hom A B 0)
    (w : ActualKoszulCohsQ1NativeRConeDisplay31 s Q₁ a h₁
      (show (⟨A⟩ : Table.OriginalHZeroObj31 Q₁.dg) ⟶ ⟨B⟩ from f)) :
    Q₁.dg.ConeOverClass31 f (nativeKoszulProjectiveArrowCone31 w.resolved) := by
  let r := w.resolved
  let p : r.left ⟶ r.right := r.arrow
  let J := actualKoszulCohsFirstDrinfeldProjectiveIn31 Q₁
  let D := actualKoszulCohsFirstDrinfeldLiftStrictDirect31 Q₁
  have ep : J = D := actualKoszulCohsFirstDrinfeldLiftStrictDirect_eq31 Q₁
  exact Table.coneOverClass_of_functorArrowDisplay31 J D ep p w.originalArrow
    (actualKoszulCohsFirstDrinfeldLiftStrictDirectNumeratorCone31 Q₁ p)

#print axioms actualKoszulCohsQ1NativeRConeDisplay_represents31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
