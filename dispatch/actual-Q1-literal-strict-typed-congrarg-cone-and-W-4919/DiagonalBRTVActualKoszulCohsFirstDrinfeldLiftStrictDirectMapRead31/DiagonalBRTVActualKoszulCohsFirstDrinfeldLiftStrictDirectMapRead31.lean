import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstDrinfeldLiftStrictDirect31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstLiftedStrictConeClass31

/-! Inspect the map field of the one-layer strict Q₁ ingress. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable (Q : ActualKoszulCohsFirstDrinfeldLiftModel31 F)

open TableHomLift31 (liftTable liftHZeroEquiv31 liftHZeroEquiv31_cls upTest31)
open DiagonalClasses (onH cls)
variable {A B : actualKoszulFiniteProjectiveObj31 F} (f : A ⟶ B)

theorem actualKoszulCohsFirstDrinfeldLiftStrictDirectMapConeClass31 :
    (actualKoszulCohsFirstDrinfeldLiftStrictDirect31 Q).map f =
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
  let U := liftTable L
  let J : U.Hom A B 0 →ₗ[k] Q.dg.Hom A B 0 := onH (Q.ingress.map A B) 0
  let l : U.Hom A B 0 := liftHZeroEquiv31 L A B (cls (L.hom A B) 0 x)
  let y : U.Hom A B 0 := Table.degreeZero (upTest31 c).f
  have e : l = y := eqLift
  have hj : J l = J y :=
    @congrArg (U.Hom A B 0) (Q.dg.Hom A B 0) (fun z : U.Hom A B 0 => J z) l y e
  dsimp only [actualKoszulCohsFirstDrinfeldLiftStrictDirect31,TableHomLift31.strictClosedLiftHZeroDirect31]
  exact hj

#print axioms actualKoszulCohsFirstDrinfeldLiftStrictDirectMapConeClass31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
