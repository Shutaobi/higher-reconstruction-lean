import HigherReconstruction.DiagonalBRTVStrictClosedLiftHZeroDirect31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstDrinfeldLiftEveryArrowRoof31

/-! The well-sized first dg strict ingress is exactly the same
actual ordinary functor in a typed one-layer record. The functor
equality is on the full original projective source. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
open TableHomLift31 (strictClosedLiftHZeroDirect31 strictClosedLiftHZeroDirect_eq31)
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable (Q : ActualKoszulCohsFirstDrinfeldLiftModel31 F)

def actualKoszulCohsFirstDrinfeldLiftStrictDirect31 :
    actualKoszulFiniteProjectiveObj31 F ⥤ Table.OriginalHZeroObj31 Q.dg :=
  strictClosedLiftHZeroDirect31 (L:=actualKoszulFiniteProjectiveCohsTable31 F) (M:=Q.dg)
    (C:=actualKoszulFiniteProjectiveObj31 F) Q.ingress id
      (fun {_ _} f => actualCohsFoldSourceStrictCycle31 f) (fun _ => rfl)
      (fun {_ _ _} f g => actualKoszulCohsSourceStrictCycle_comp31 f g)

theorem actualKoszulCohsFirstDrinfeldLiftStrictDirect_eq31 :
    actualKoszulCohsFirstDrinfeldLiftStrictHZero31 Q = actualKoszulCohsFirstDrinfeldLiftStrictDirect31 Q := by
  unfold actualKoszulCohsFirstDrinfeldLiftStrictHZero31 actualKoszulCohsStrictToHZero31
    actualKoszulCohsFirstDrinfeldLiftIngressHZero31 actualKoszulCohsFirstDrinfeldLiftStrictDirect31
  exact strictClosedLiftHZeroDirect_eq31 (L:=actualKoszulFiniteProjectiveCohsTable31 F) (M:=Q.dg)
    (C:=actualKoszulFiniteProjectiveObj31 F) Q.ingress id
      (fun {_ _} f => actualCohsFoldSourceStrictCycle31 f) (fun _ => rfl)
      (fun {_ _ _} f g => actualKoszulCohsSourceStrictCycle_comp31 f g)

#print axioms actualKoszulCohsFirstDrinfeldLiftStrictDirect31
#print axioms actualKoszulCohsFirstDrinfeldLiftStrictDirect_eq31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
