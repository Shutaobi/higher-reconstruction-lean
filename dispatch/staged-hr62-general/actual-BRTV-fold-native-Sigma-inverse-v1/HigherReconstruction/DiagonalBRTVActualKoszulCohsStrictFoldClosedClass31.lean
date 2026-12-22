import HigherReconstruction.DiagonalBRTVActualKoszulCohsStrictToHZero31

/-! The strict Fold map on original H⁰ reads the representative
already used in the actual linear and chain-level Fold. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}

theorem actualKoszulCohsStrictFold_closedClass31 {A B : actualKoszulFiniteProjectiveObj31 F} (f : A ⟶ B) :
    (actualKoszulCohsStrictFold31 F).map f =
      Table.degreeZero (actualCohsFoldLiteralStrictCycle31 (A:=A) (B:=B)
        (show A.val ⟶ B.val from f)) :=
  Table.closedHZeroReadbackFunctor31_class (actualCohsFoldLiteralReadback31 F)
    (actualCohsFoldSourceStrictCycle31 (A:=A) (B:=B) (show A.val ⟶ B.val from f))

#print axioms actualKoszulCohsStrictFold_closedClass31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
