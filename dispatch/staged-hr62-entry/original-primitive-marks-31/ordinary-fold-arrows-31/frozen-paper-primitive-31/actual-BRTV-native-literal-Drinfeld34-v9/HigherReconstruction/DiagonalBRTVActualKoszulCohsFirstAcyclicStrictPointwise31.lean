import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstAcyclicPullbackProperty31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstAcyclicLiftedMapRead31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsLiftedAcyclicStrictConeIff31

/-! Match the pulled-back actual represented-arrow property and the exact
native strict cone criterion using the typed lifted class equation. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
open DiagonalEnriched (Acyclic)
open TableHomLift31 (liftTable liftHZeroEquiv31 liftTableHZeroUp31)
universe u
variable {k I : Type u} [Field k]

variable {F : P k I} {A B : actualKoszulFiniteProjectiveObj31 F}

theorem actualKoszulCohsFirstRepresentedAcyclic_strictPointwise31 (g : A ⟶ B) :
    actualKoszulCohsFirstAcyclicPullbackProperty31 F ((actualKoszulCohsStrictToHZero31 F).map g) ↔
      actualKoszulCohsChosenAcyclicConeProperty31 F g := by
  let L := actualKoszulFiniteProjectiveCohsTable31 F
  let x : (liftTable L).Hom A B 0 := (liftTableHZeroUp31 L).map
    ((actualKoszulCohsStrictToHZero31 F).map g)
  let y : (liftTable L).Hom A B 0 := liftHZeroEquiv31 L A B
    (Table.degreeZero (actualCohsFoldSourceStrictCycle31 (A:=A) (B:=B) g))
  let hasCone : (liftTable L).Hom A B 0 → Prop := fun f =>
    ∃ Z : actualKoszulFiniteProjectiveObj31 F,
      (liftTable L).ConeOverClass31 f Z ∧ Acyclic Z.val.base.cochain
  have he : x = y := actualKoszulCohsFirstAcyclicLiftedMap_read31 (A:=A) (B:=B) g
  have h : hasCone y ↔ actualKoszulCohsChosenAcyclicConeProperty31 F g :=
    actualKoszulCohsLiftedAcyclic_strictCone_iff31 (A:=A) (B:=B) g
  have hxy : hasCone x ↔ hasCone y := by rw [he]
  change hasCone x ↔ actualKoszulCohsChosenAcyclicConeProperty31 F g
  exact hxy.trans h

#print axioms actualKoszulCohsFirstRepresentedAcyclic_strictPointwise31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
