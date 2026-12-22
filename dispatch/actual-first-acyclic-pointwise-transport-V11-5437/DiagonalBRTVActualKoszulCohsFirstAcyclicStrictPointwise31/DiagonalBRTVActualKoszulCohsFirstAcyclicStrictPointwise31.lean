import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstAcyclicPullbackProperty31
import HigherReconstruction.DiagonalBRTVTableHomLiftClosedZeroConeTransport31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsLiftedAcyclicStrictConeIff31

/-! Apply the abstract transport using a typed exact native cone test.
Both inverse-image functors are the same original class projection and
literal Hom lift, with no change of labels or strict cycles. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
open DiagonalEnriched (Acyclic)
open TableHomLift31 (liftTable liftHZeroEquiv31 liftedRepresentedFamily_ofStrictClosedZero_transport31)
universe u
variable {k I : Type u} [Field k]
variable {F : P k I} {A B : actualKoszulFiniteProjectiveObj31 F}

theorem actualKoszulCohsFirstRepresentedAcyclic_strictPointwise31 (g : A ⟶ B) :
    ((actualKoszulCohsFirstAcyclicPullbackProperty31 F).inverseImage
      (actualKoszulCohsStrictToHZero31 F)) g ↔ actualKoszulCohsChosenAcyclicConeProperty31 F g := by
  let L := actualKoszulFiniteProjectiveCohsTable31 F
  let z : ∀ {X Y : actualKoszulFiniteProjectiveObj31 F}, (X ⟶ Y) → L.ZMap X Y 0 :=
    fun {_ _} f => actualCohsFoldSourceStrictCycle31 f
  let Acy : actualKoszulFiniteProjectiveObj31 F → Prop := fun Z => Acyclic Z.val.base.cochain
  let mid : Prop := ∃ Z : actualKoszulFiniteProjectiveObj31 F, (liftTable L).ConeOverClass31
    (liftHZeroEquiv31 L A B (Table.degreeZero (z g))) Z ∧ Acy Z
  let goalProp : Prop := actualKoszulCohsChosenAcyclicConeProperty31 F g
  have hTest : mid ↔ goalProp := actualKoszulCohsLiftedAcyclic_strictCone_iff31 (A:=A) (B:=B) g
  exact liftedRepresentedFamily_ofStrictClosedZero_transport31
    (C:=actualKoszulFiniteProjectiveObj31 F) L Acy id z (fun _ => rfl)
    (fun {_ _ _} f g => actualKoszulCohsSourceStrictCycle_comp31 f g)
    g goalProp hTest

#print axioms actualKoszulCohsFirstRepresentedAcyclic_strictPointwise31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
