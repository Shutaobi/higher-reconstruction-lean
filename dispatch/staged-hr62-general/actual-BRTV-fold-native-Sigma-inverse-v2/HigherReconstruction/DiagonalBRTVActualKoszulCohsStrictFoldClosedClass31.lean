import HigherReconstruction.DiagonalBRTVActualKoszulCohsStrictToHZero31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsStrictFoldInversionArgument31

/-! Read the exact strict Fold map in the already pinned literal Hom
carrier before taking a comparison with its closed representative. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}

def actualKoszulCohsStrictFoldMapClass31 {A B : actualKoszulFiniteProjectiveObj31 F} (f : A ⟶ B) :
    (Z2.literal (algebraMap k (P k I)) F).dg.Hom (actualCohsFoldLabel31 A) (actualCohsFoldLabel31 B) 0 :=
  (actualKoszulCohsStrictFold31 F).map (X:=A) (Y:=B) f

theorem actualKoszulCohsStrictFold_mapClass_eqData31 {A B : actualKoszulFiniteProjectiveObj31 F} (f : A ⟶ B) :
    actualKoszulCohsStrictFoldMapClass31 f = actualKoszulCohsStrictFoldDataClass31 f :=
  DiagonalClasses.onH_cls ((actualCohsFoldLiteralReadback31 F).chain A B)
    (actualCohsFoldSourceStrictCycle31 (A:=A) (B:=B) (show A.val ⟶ B.val from f))

theorem actualKoszulCohsStrictFold_closedClass31 {A B : actualKoszulFiniteProjectiveObj31 F} (f : A ⟶ B) :
    actualKoszulCohsStrictFoldMapClass31 f =
      Table.degreeZero (actualCohsFoldLiteralStrictCycle31 (A:=A) (B:=B)
        (show A.val ⟶ B.val from f)) :=
  (actualKoszulCohsStrictFold_mapClass_eqData31 f).trans (actualKoszulCohsStrictFoldDataClass_read31 f)

#print axioms actualKoszulCohsStrictFoldMapClass31
#print axioms actualKoszulCohsStrictFold_mapClass_eqData31
#print axioms actualKoszulCohsStrictFold_closedClass31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
