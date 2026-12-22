import HigherReconstruction.DiagonalShiftRowsSelectedLHActualTransferredIncidenceGrade21
import HigherReconstruction.DiagonalShiftRowsSelectedLHActualCoefficientFeed21

/-! The original typed feeds re-encode to the actual signed transfer
cores on every true nonempty word. This is not just a unary class read:
the actual arbitrary-word endpoints and integer grades are used to
recover all finite coefficients in the literal ShiftRows.place block. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
open ContactDescent.Small ContactDescent.Small.SelectedCells
open ContactDescent.Small.SelectedCells.FiniteTw
open DiagonalTower DiagonalClasses DiagonalEnriched
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped Classical TensorProduct

variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (C : UnitSDR S)

private theorem selectedLHActualNativeCoreSupport21 {i j : Slot.{0}} {n : ℤ}
    {x : Words k S.labels.Label}
    (hx : x ∈ Supported k (fun w : List S.labels.Label =>
      S.matrixIncidence.Path i j w ∧ degree S.labels.degree w = n))
    (a : S.labels.Label) (ha : a ∈ (corestrict x).support) :
    (S.matrixIncidence.source a = i ∧ S.matrixIncidence.target a = j) ∧ S.labels.degree a = n := by
  have nz := Finsupp.mem_support_iff.mp ha
  rw [corestrict_coeff, coeff_eval] at nz
  have hw : S.matrixIncidence.Path i j [a] ∧ degree S.labels.degree [a] = n :=
    (Finsupp.mem_supported k x).mp hx (Finsupp.mem_support_iff.mpr nz)
  have pa : S.matrixIncidence.Path (S.matrixIncidence.source a)
      (S.matrixIncidence.target a) [a] := .cons rfl rfl (.nil _)
  obtain ⟨hi,hj⟩ := Composable.ends hw.1 pa (List.cons_ne_nil _ _)
  refine ⟨⟨hi.symm,hj.symm⟩,?_⟩
  simpa [degree] using hw.2

theorem selectedLHActualProjectFeed_coreOn21 {i j : Slot.{0}} {w : List (Letter S)}
    (p : (inc S).Path i j w) (ne : w ≠ []) :
    transferRows S (selectedLHActualProjectFeed21 S C) w = selectedLHProjectionTaylor21 S C w := by
  rw [transferRows, entries_on (selectedLHActualProjectFeed21 S C) p ne]
  change S.row i j (degree (g S) w+0+1)
    (selectedLHActualReadCohomologyRow21 S i j (degree (g S) w+0+1)
      (selectedLHProjectionTaylor21 S C w)) = selectedLHProjectionTaylor21 S C w
  apply selectedLHActualReadCohomologyRow_reconstruct21 S
  intro a ha
  change a ∈ (corestrict (selectedLHPerturbedProjection21 S C (word w))).support at ha
  have e := selectedLHActualNativeCoreSupport21 S
    (selectedLHActualPerturbedProjection_incidenceGrade21 S C p) a ha
  exact ⟨e.1,by have h := e.2; omega⟩

theorem selectedLHActualOperationFeed_coreOn21 {i j : Slot.{0}} {w : List S.labels.Label}
    (p : S.matrixIncidence.Path i j w) (ne : w ≠ []) :
    operation S (selectedLHActualOperationFeed21 S C) w = selectedLHOperationTaylor21 S C w := by
  rw [operation, entries_on (selectedLHActualOperationFeed21 S C) p ne]
  change S.row i j (degree S.labels.degree w+1+1)
    (selectedLHActualReadCohomologyRow21 S i j (degree S.labels.degree w+1+1)
      (selectedLHOperationTaylor21 S C w)) = selectedLHOperationTaylor21 S C w
  apply selectedLHActualReadCohomologyRow_reconstruct21 S
  intro a ha
  change a ∈ (-(corestrict (selectedLHTransferredBarD21 S C (word w)))).support at ha
  rw [Finsupp.support_neg] at ha
  have e := selectedLHActualNativeCoreSupport21 S
    (selectedLHActualTransferredBarD_incidenceGrade21 S C p) a ha
  exact ⟨e.1,by have h := e.2; omega⟩

#print axioms selectedLHActualProjectFeed_coreOn21
#print axioms selectedLHActualOperationFeed_coreOn21
end HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
end
