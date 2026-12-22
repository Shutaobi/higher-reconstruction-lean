import HigherReconstruction.DiagonalBRTVActualKoszulCohsFoldLiteralQuasiInvertible31
import HigherReconstruction.DiagonalBRTVOriginalTableClosedZeroCategoryGlue31

/-! Apply the generic class-isomorphism bridge to the original
literal candidate. All actual morphisms already have typed data. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh PointRecovery.Morita CategoryTheory
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}

theorem actualCohsFoldLiteral_quasiIsIso31 {A B : actualKoszulFiniteProjectiveObj31 F}
    (f : A.val ⟶ B.val) (hf : quasi31 F f) :
    IsIso ((actualCohsFoldLiteralHZeroFunctor31 F).map
      (show (⟨A⟩ : Table.OriginalHZeroObj31 (actualKoszulFiniteProjectiveCohsTable31 F)) ⟶ ⟨B⟩ from
        Table.degreeZero (actualCohsFoldSourceStrictCycle31 f))) :=
  Table.closedHZeroReadbackFunctor_classIsIso31 _ _ (actualCohsFoldLiteralReadback31 F)
    (actualCohsFoldSourceStrictCycle31 f) (actualCohsFoldLiteral_quasiInvertible31 f hf)

#print axioms actualCohsFoldLiteral_quasiIsIso31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
