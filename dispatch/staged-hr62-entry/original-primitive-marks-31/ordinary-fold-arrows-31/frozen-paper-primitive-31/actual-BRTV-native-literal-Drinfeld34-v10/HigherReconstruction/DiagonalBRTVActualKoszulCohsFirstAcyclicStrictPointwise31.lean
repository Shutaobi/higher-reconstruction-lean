import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstAcyclicPullbackProperty31
import HigherReconstruction.DiagonalBRTVTableHomLiftClosedZeroConeRead31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsLiftedAcyclicStrictConeIff31

/-! The generic represented-family read is applied to precisely the
stored identity-on-label native strict functor, with its original
closed representatives and multiplication proof. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
open DiagonalEnriched (Acyclic)
open TableHomLift31 (liftedRepresentedFamily_ofStrictClosedZero_read31)
universe u
variable {k I : Type u} [Field k]
variable {F : P k I} {A B : actualKoszulFiniteProjectiveObj31 F}

theorem actualKoszulCohsFirstRepresentedAcyclic_strictPointwise31 (g : A ⟶ B) :
    actualKoszulCohsFirstAcyclicPullbackProperty31 F ((actualKoszulCohsStrictToHZero31 F).map g) ↔
      actualKoszulCohsChosenAcyclicConeProperty31 F g := by
  have h := liftedRepresentedFamily_ofStrictClosedZero_read31
    (C:=actualKoszulFiniteProjectiveObj31 F) (actualKoszulFiniteProjectiveCohsTable31 F)
    (fun Z => Acyclic Z.val.base.cochain) id
    (fun {_ _} f => actualCohsFoldSourceStrictCycle31 f) (fun _ => rfl)
    (fun {_ _ _} f g => actualKoszulCohsSourceStrictCycle_comp31 f g) g
  exact h.trans (actualKoszulCohsLiftedAcyclic_strictCone_iff31 (A:=A) (B:=B) g)

#print axioms actualKoszulCohsFirstRepresentedAcyclic_strictPointwise31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
