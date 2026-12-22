import HigherReconstruction.DiagonalBRTVActualKoszulCohsFoldLiteralLegacyHZero31
import HigherReconstruction.DiagonalBRTVOriginalTableClosedZeroCompClassRead31

/-! The compared arrows have the exact same literal source and target
labels. Use a heterogeneous read to avoid unfolding the dependent
matrix carrier across the category functor's two object projections. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh PointRecovery.Morita CategoryTheory
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}

theorem actualKoszulCohsStrictFold_mapDataClass31 {A B : actualKoszulFiniteProjectiveObj31 F} (f : A ⟶ B) :
    HEq ((actualKoszulCohsStrictFold31 F).map f)
      (actualKoszulCohsStrictFoldDataClass31 (A:=A) (B:=B) f) := by
  unfold actualKoszulCohsStrictFold31 actualKoszulCohsStrictToHZero31 actualCohsFoldLiteralHZeroFunctor31
    actualKoszulCohsStrictFoldDataClass31
  exact Table.originalFunctorClosedHZero_map31
    (actualKoszulFiniteProjectiveCohsTable31 F) (Z2.literal (algebraMap k (P k I)) F).dg
    (actualCohsFoldLiteralReadback31 F) id (fun {_ _} g => actualCohsFoldSourceStrictCycle31 g)
    (fun _ => rfl) (fun {_ _ _} g h => actualKoszulCohsSourceStrictCycle_comp31 g h) f

theorem actualKoszulCohsStrictFold_mapLegacy31 {A B : actualKoszulFiniteProjectiveObj31 F} (f : A ⟶ B) :
    HEq ((actualKoszulCohsStrictFold31 F).map f)
      (Table.degreeZero (actualCohsFoldLiteralLegacyCycle31 (A:=A) (B:=B) (show A.val ⟶ B.val from f))) :=
  (actualKoszulCohsStrictFold_mapDataClass31 (A:=A) (B:=B) f).trans
    (heq_of_eq (actualKoszulCohsStrictFoldDataClass_legacy31 (A:=A) (B:=B) f))

#print axioms actualKoszulCohsStrictFold_mapDataClass31
#print axioms actualKoszulCohsStrictFold_mapLegacy31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
