import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstLiftedStrictConeClass31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstDrinfeldFoldLiftHZero31

/-! The strict H⁰ image of the actual chosen native arrow is the
degree-zero class of the same lifted cone-map, before applying
any condition asserting that the target is a localization. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
open TableHomLift31 (liftHZeroEquiv31 liftHZeroEquiv31_cls upCycleGrade31 upTest31)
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
  have ex : (upTest31 c).f = upCycleGrade31 (L.hom A B) 0 x :=
    Subtype.ext (congrArg (fun z : L.ZMap A B 0 => ULift.up z.val) (actualKoszulCohsProjectiveConeTest_f31 f))
  change onH (Q.ingress.map A B) 0 (liftHZeroEquiv31 L A B (cls (L.hom A B) 0 x)) =
    onH (Q.ingress.map A B) 0 (Table.degreeZero (upTest31 c).f)
  rw [liftHZeroEquiv31_cls,ex]
  rfl

#print axioms actualKoszulCohsFirstDrinfeldLiftStrictMapConeClass31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
