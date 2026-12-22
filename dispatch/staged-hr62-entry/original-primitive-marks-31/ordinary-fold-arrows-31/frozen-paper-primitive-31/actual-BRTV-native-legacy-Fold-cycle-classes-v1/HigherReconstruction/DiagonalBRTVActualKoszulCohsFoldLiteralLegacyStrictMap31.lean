import HigherReconstruction.DiagonalBRTVActualKoszulCohsFoldLiteralLegacyHZero31

/-! Read the map of the actual K-projective strict Fold functor as the old same-table H⁰ cycle, not just as an object match. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh PointRecovery.Morita CategoryTheory
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}

theorem actualKoszulCohsStrictFold_mapDataClass31 {A B : actualKoszulFiniteProjectiveObj31 F} (f : A ⟶ B) :
    (actualKoszulCohsStrictFold31 F).map f =
      actualKoszulCohsStrictFoldDataClass31 (A:=A) (B:=B) f :=
  Table.closedHZeroReadbackFunctor31_class (actualCohsFoldLiteralReadback31 F)
    (actualCohsFoldSourceStrictCycle31 (A:=id A) (B:=id B) (show A.val ⟶ B.val from f))

theorem actualKoszulCohsStrictFold_mapLegacy31 {A B : actualKoszulFiniteProjectiveObj31 F} (f : A ⟶ B) :
    (actualKoszulCohsStrictFold31 F).map f =
      Table.degreeZero (actualCohsFoldLiteralLegacyCycle31 (A:=A) (B:=B) (show A.val ⟶ B.val from f)) :=
  (actualKoszulCohsStrictFold_mapDataClass31 (A:=A) (B:=B) f).trans
    (actualKoszulCohsStrictFoldDataClass_legacy31 (A:=A) (B:=B) f)

#print axioms actualKoszulCohsStrictFold_mapDataClass31
#print axioms actualKoszulCohsStrictFold_mapLegacy31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
