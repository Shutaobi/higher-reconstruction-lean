import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeRawShiftLabels21

/-! Actual local units of the reindexed selected mixed table.
They are the original singleton marks, not one global unit. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k K : Type} [Field k] [Field K] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T)
variable {m : Ops K S.labels.Label}
    (st : Objectwise S.matrixIncidence S.labels.degree S.unitLabel m)

def relativeRawUnitLetter21 (i : Slot.{0}) : Sigma (relativeRawDegreeIndex21 S) :=
  relativeRawLabelEquiv21 S (S.unitLabel i)

include st in
theorem relativeRawUnit_degree21 (i : Slot.{0}) :
    susp (relativeRawDegreeIndex21 S) (relativeRawUnitLetter21 S i) = -1 :=
  (relativeRawLabelEquiv_degree21 S (S.unitLabel i)).trans (st.unit_degree i)

include st in
theorem relativeRawOps_leftUnit21 (a : S.labels.Label) :
    relativeRawOps21 S m [relativeRawUnitLetter21 S (S.matrixIncidence.source a),
      relativeRawLabelEquiv21 S a] = Finsupp.single (relativeRawLabelEquiv21 S a) (-1) := by
  simp only [relativeRawOps21, relativeRawUnitLetter21, List.map_cons, List.map_nil,
    Equiv.symm_apply_apply]
  rw [st.lunit, Finsupp.mapDomain_single]

include st in
theorem relativeRawOps_rightUnit21 (a : S.labels.Label) :
    relativeRawOps21 S m [relativeRawLabelEquiv21 S a,
      relativeRawUnitLetter21 S (S.matrixIncidence.target a)] =
        Finsupp.single (relativeRawLabelEquiv21 S a) (koszulSign K (S.labels.degree a)) := by
  simp only [relativeRawOps21, relativeRawUnitLetter21, List.map_cons, List.map_nil,
    Equiv.symm_apply_apply]
  rw [st.runit, Finsupp.mapDomain_single]

#print axioms relativeRawUnit_degree21
#print axioms relativeRawOps_leftUnit21
#print axioms relativeRawOps_rightUnit21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
