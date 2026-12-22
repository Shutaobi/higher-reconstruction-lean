import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstLiftedStrictConeClass31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstDrinfeldLiftStrictMapFac31

/-! The strict H⁰ image of the actual chosen native arrow is the
degree-zero class of the same lifted cone-map, before applying
any condition asserting that the target is a localization. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
open TableHomLift31 (liftHZeroEquiv31 liftHZeroEquiv31_cls upTest31)
open DiagonalClasses (onH cls)
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable (Q : ActualKoszulCohsFirstDrinfeldLiftModel31 F)
variable {A B : actualKoszulFiniteProjectiveObj31 F} (f : A ⟶ B)

theorem actualKoszulCohsFirstDrinfeldLiftStrictMapConeClass31 :
    (actualKoszulCohsStrictToHZero31 F ⋙ actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q).map f =
      (show Q.dg.Hom A B 0 from onH (Q.ingress.map A B) 0
        (Table.degreeZero (upTest31 (actualKoszulCohsProjectiveConeTest31 f)).f)) := by
  let L := actualKoszulFiniteProjectiveCohsTable31 F
  let x := actualCohsFoldSourceStrictCycle31 (A:=A) (B:=B) f
  let c := actualKoszulCohsProjectiveConeTest31 f
  have hcx : c.f = x := actualKoszulCohsProjectiveConeTest_f31 f
  have hcls : cls (L.hom A B) 0 c.f = cls (L.hom A B) 0 x := congrArg (cls (L.hom A B) 0) hcx
  have hLift :
      liftHZeroEquiv31 L A B (cls (L.hom A B) 0 c.f) = Table.degreeZero (upTest31 c).f :=
    liftHZeroEquiv31_cls L c.f
  have eqLift : liftHZeroEquiv31 L A B (cls (L.hom A B) 0 x) = Table.degreeZero (upTest31 c).f :=
    (congrArg (liftHZeroEquiv31 L A B) hcls).symm.trans hLift
  let P := actualKoszulCohsStrictToHZero31 F
  let J := actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q
  let y : L.Hom A B 0 := P.map f
  have ey : y = cls (L.hom A B) 0 x := actualKoszulCohsStrictToHZero_mapCycle31 f
  have ej : J.map (P.map f) = onH (Q.ingress.map A B) 0 (liftHZeroEquiv31 L A B y) :=
    actualKoszulCohsFirstDrinfeldLiftIngressHZero_map31 Q A B y
  calc
    _ = J.map (P.map f) := rfl
    _ = onH (Q.ingress.map A B) 0 (liftHZeroEquiv31 L A B y) := ej
    _ = _ := congrArg (onH (Q.ingress.map A B) 0)
      ((congrArg (liftHZeroEquiv31 L A B) ey).trans eqLift)

#print axioms actualKoszulCohsFirstDrinfeldLiftStrictMapConeClass31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
