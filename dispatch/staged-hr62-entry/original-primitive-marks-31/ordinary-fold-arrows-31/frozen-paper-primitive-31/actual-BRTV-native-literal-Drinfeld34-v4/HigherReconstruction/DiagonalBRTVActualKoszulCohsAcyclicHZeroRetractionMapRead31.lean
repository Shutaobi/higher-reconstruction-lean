import HigherReconstruction.DiagonalBRTVActualKoszulCohsAcyclicStrictHZeroRetraction31

/-! Read the actual strict projection map before applying the already
checked original homotopy retraction, to keep the H⁰ cast small. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
open DiagonalEnriched (Acyclic)
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable {A B : actualKoszulFiniteProjectiveObj31 F}

theorem actualKoszulCohsStrictHZero_mapDegreeZero31 (f : A ⟶ B) :
    (actualKoszulCohsStrictToHZero31 F).map f =
      Table.degreeZero (actualCohsFoldSourceStrictCycle31 (A:=A) (B:=B) f) := rfl

theorem actualKoszulCohs_acyclic_of_HZeroRetractionMap31 (f : A ⟶ B) (g : B ⟶ A)
    (h : (actualKoszulCohsStrictToHZero31 F).map (f ≫ g) = (actualKoszulCohsStrictToHZero31 F).map (𝟙 A))
    (hB : Acyclic B.val.base.cochain) : Acyclic A.val.base.cochain :=
  actualKoszulCohs_acyclic_of_strictHZeroRetraction31 f g
    ((actualKoszulCohsStrictHZero_mapDegreeZero31 (f ≫ g)).symm.trans
      (h.trans (actualKoszulCohsStrictHZero_mapDegreeZero31 (𝟙 A)))) hB

#print axioms actualKoszulCohsStrictHZero_mapDegreeZero31
#print axioms actualKoszulCohs_acyclic_of_HZeroRetractionMap31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
