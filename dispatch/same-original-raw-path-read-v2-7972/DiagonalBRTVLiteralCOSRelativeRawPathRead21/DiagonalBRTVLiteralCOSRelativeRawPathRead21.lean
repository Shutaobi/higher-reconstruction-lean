import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeRawShiftLabels21
import HigherReconstruction.LQProof

/-! Reindex the actual old path tags through the existing degree-first
bijection. Incidence and off-path vanishing are read from the same
objectwise table, not hypotheses on a new model. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped Classical
variable {k K : Type} [Field k] [Field K] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T)

def relativeRawIncidence21 : Incidence (Sigma (relativeRawDegreeIndex21 S)) Slot.{0} :=
  ⟨fun a => S.matrixIncidence.source ((relativeRawLabelEquiv21 S).symm a),
    fun a => S.matrixIncidence.target ((relativeRawLabelEquiv21 S).symm a)⟩

theorem relativeRawPath_toOld21 {i j : Slot.{0}} {w : List (Sigma (relativeRawDegreeIndex21 S))}
    (p : (relativeRawIncidence21 S).Path i j w) :
    S.matrixIncidence.Path i j (w.map (relativeRawLabelEquiv21 S).symm) := by
  induction p with
  | nil => exact .nil _
  | cons hi hj tail ih => exact .cons hi hj ih

theorem relativeRawPath_ofOld21 {i j : Slot.{0}} {w : List (Sigma (relativeRawDegreeIndex21 S))}
    (p : S.matrixIncidence.Path i j (w.map (relativeRawLabelEquiv21 S).symm)) :
    (relativeRawIncidence21 S).Path i j w := by
  induction w generalizing i with
  | nil =>
      change S.matrixIncidence.Path i j [] at p
      cases p
      exact .nil _
  | cons a w ih =>
      change S.matrixIncidence.Path i j
        ((relativeRawLabelEquiv21 S).symm a :: w.map (relativeRawLabelEquiv21 S).symm) at p
      cases p with
      | cons hi hj q => exact .cons hi hj (ih q)

theorem relativeRawOps_typed21 {m : Ops K S.labels.Label}
    (st : Objectwise S.matrixIncidence S.labels.degree S.unitLabel m) :
    FiniteTw.IncidenceRow (relativeRawIncidence21 S) (relativeRawIncidence21 S) (relativeRawOps21 S m) := by
  intro w i j p a ha
  have h : a ∈ (Finsupp.mapDomain (relativeRawLabelEquiv21 S)
      (m (w.map (relativeRawLabelEquiv21 S).symm))).support := ha
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support h)
  exact (by simpa only [relativeRawIncidence21, Equiv.symm_apply_apply] using
    st.typed (relativeRawPath_toOld21 S p) b hb)

theorem relativeRawOps_off21 {m : Ops K S.labels.Label}
    (st : Objectwise S.matrixIncidence S.labels.degree S.unitLabel m) :
    FiniteTw.Composable.Off (relativeRawIncidence21 S) (relativeRawOps21 S m) := by
  intro w hw
  have hoff : ¬ ∃ i j, S.matrixIncidence.Path i j (w.map (relativeRawLabelEquiv21 S).symm) := by
    rintro ⟨i,j,p⟩
    exact hw ⟨i,j,relativeRawPath_ofOld21 S p⟩
  change Finsupp.mapDomain (relativeRawLabelEquiv21 S)
    (m (w.map (relativeRawLabelEquiv21 S).symm)) = 0
  rw [st.off _ hoff, Finsupp.mapDomain_zero]

#print axioms relativeRawPath_toOld21
#print axioms relativeRawPath_ofOld21
#print axioms relativeRawOps_typed21
#print axioms relativeRawOps_off21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
