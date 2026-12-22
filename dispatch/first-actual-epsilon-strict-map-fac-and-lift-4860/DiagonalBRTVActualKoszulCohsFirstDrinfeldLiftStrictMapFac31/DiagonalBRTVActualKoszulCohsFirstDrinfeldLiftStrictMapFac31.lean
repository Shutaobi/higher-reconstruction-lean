import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstDrinfeldFoldLiftHZero31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsStrictToHZero31

/-! Typed map readbacks at each of the original strict-source and
first lifted-ingress interfaces. These avoid reducing the composed
functor and the native cone simultaneously. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
open TableHomLift31 (liftHZeroEquiv31)
open DiagonalClasses (onH)
universe u
variable {k I : Type u} [Field k] {F : P k I}

theorem actualKoszulCohsStrictToHZero_mapCycle31 {A B : actualKoszulFiniteProjectiveObj31 F} (f : A ⟶ B) :
    (show (actualKoszulFiniteProjectiveCohsTable31 F).Hom A B 0 from (actualKoszulCohsStrictToHZero31 F).map f) =
      Table.degreeZero (actualCohsFoldSourceStrictCycle31 (A:=A) (B:=B) f) := rfl

theorem actualKoszulCohsFirstDrinfeldLiftIngressHZero_map31 (Q : ActualKoszulCohsFirstDrinfeldLiftModel31 F)
    (A B : actualKoszulFiniteProjectiveObj31 F) (f : (actualKoszulFiniteProjectiveCohsTable31 F).Hom A B 0) :
    (show Q.dg.Hom A B 0 from (actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q).map
      (show (⟨A⟩ : Table.OriginalHZeroObj31 (actualKoszulFiniteProjectiveCohsTable31 F)) ⟶ ⟨B⟩ from f)) =
    onH (Q.ingress.map A B) 0 (liftHZeroEquiv31 (actualKoszulFiniteProjectiveCohsTable31 F) A B f) := rfl

#print axioms actualKoszulCohsStrictToHZero_mapCycle31
#print axioms actualKoszulCohsFirstDrinfeldLiftIngressHZero_map31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
