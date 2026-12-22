import HigherReconstruction.DiagonalBRTVActualKoszulCohsStrictToHZero31

/-! The original projective strict projection is exactly the
cohomology class of its native closed degree-zero representative. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] {F : P k I}

theorem actualKoszulCohsStrictToHZero_mapCycle31 {A B : actualKoszulFiniteProjectiveObj31 F} (f : A ⟶ B) :
    (show (actualKoszulFiniteProjectiveCohsTable31 F).Hom A B 0 from (actualKoszulCohsStrictToHZero31 F).map f) =
      Table.degreeZero (actualCohsFoldSourceStrictCycle31 (A:=A) (B:=B) f) := rfl

#print axioms actualKoszulCohsStrictToHZero_mapCycle31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
