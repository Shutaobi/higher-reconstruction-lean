import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstLiftedStrictConeClass31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstDrinfeldFoldLiftHZero31
import HigherReconstruction.DiagonalBRTVStrictLiftHZeroStrictClosedMapEq31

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
  let o : actualKoszulFiniteProjectiveObj31 F → actualKoszulFiniteProjectiveObj31 F := id
  let r : ∀ {U V : actualKoszulFiniteProjectiveObj31 F}, (U ⟶ V) → L.ZMap (o U) (o V) 0 :=
    fun {_ _} g => actualCohsFoldSourceStrictCycle31 g
  let j : Table.StrictConeFunctor31 (TableHomLift31.liftTable L) Q.dg (fun U => U) := Q.ingress
  have hd : liftHZeroEquiv31 L (o A) (o B) (Table.degreeZero (r f)) = Table.degreeZero (upTest31 c).f :=
    eqLift
  unfold actualKoszulCohsStrictToHZero31 actualKoszulCohsFirstDrinfeldLiftIngressHZero31
  exact TableHomLift31.strictLiftHZero_comp_strictClosed_map_eq31 (L:=L) (M:=Q.dg)
    (C:=actualKoszulFiniteProjectiveObj31 F) (X:=A) (Y:=B) j o r
      (fun _ => rfl) (fun {_ _ _} g t => actualKoszulCohsSourceStrictCycle_comp31 g t)
      f (Table.degreeZero (upTest31 c).f) hd

#print axioms actualKoszulCohsFirstDrinfeldLiftStrictMapConeClass31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
