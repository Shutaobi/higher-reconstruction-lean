import HigherReconstruction.DiagonalShiftRowsSelectedLHActualBinaryForm21
import HigherReconstruction.DiagonalShiftRowsSelectedLHActualPerturbationIncidence21
import HigherReconstruction.DiagonalShiftRowsSelectedLHActualHomotopyParity21

/-! Joint endpoint and integer-degree support of precisely the finite
perturbed projection A and the transferred differential AδI. The
original degree -1 H and +1 δ give degree zero for δH. The exact signed
complex comparison and square are independent. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
open ContactDescent.Small ContactDescent.Small.SelectedCells
open ContactDescent.Small.SelectedCells.FiniteTw
open DiagonalTower DiagonalClasses DiagonalEnriched
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped Classical TensorProduct

variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (C : UnitSDR S)

theorem selectedLHActualDeltaH_integerGrade21 {n : ℤ} {x : Words k (Letter S)}
    (hx : x ∈ Homogeneous k (g S) n) :
    selectedLHProjectPerturbationStep21 S C x ∈ Homogeneous k (g S) n := by
  have hH : selectedLHBarHomotopy21 S C x ∈ Homogeneous k (g S) (n-1) := by
    apply map_mem_of_single (selectedLHBarHomotopy21 S C) _
    intro v hv
    have nV : degree (g S) (FreeMonoid.toList v) = n := (Finsupp.mem_supported k _).mp hx hv
    change selectedLHBarHomotopy21 S C (word (FreeMonoid.toList v)) ∈ _
    rw [← nV]
    exact selectedLHBarHomotopy_wordGrade21 S C (FreeMonoid.toList v)
  change selectedLHBinaryPerturbation21 S (selectedLHBarHomotopy21 S C x) ∈ _
  have h := (selectedLHActualBinaryForm21 S).grade hH
  rw [sub_add_cancel] at h
  exact h

theorem selectedLHActualPerturbedProjection_incidenceGrade21 {i j : Slot.{0}}
    {w : List (Letter S)} (p : (inc S).Path i j w) :
    selectedLHPerturbedProjection21 S C (word w) ∈ Supported k
      (fun v : List S.labels.Label => S.matrixIncidence.Path i j v ∧
        degree S.labels.degree v = degree (g S) w) := by
  let V := Supported k (fun v : List (Letter S) => (inc S).Path i j v ∧
    degree (g S) v = degree (g S) w)
  have preserve (x : Words k (Letter S)) (hx : x ∈ V) :
      selectedLHProjectPerturbationStep21 S C x ∈ V := by
    have hp : x ∈ Supported k ((inc S).Path i j) := supported_imp hx (fun _ h => h.1)
    have hg : x ∈ Homogeneous k (g S) (degree (g S) w) := supported_imp hx (fun _ h => h.2)
    exact supported_inter (selectedLHActualDeltaH_incidenceLinear21 S C hp)
      (selectedLHActualDeltaH_integerGrade21 S C hg)
  have h := geom_invariant (selectedLHProjectPerturbationStep21 S C) V preserve (w.length+1)
    (supported_word ⟨p,rfl⟩)
  rw [selectedLHPerturbedProjection_word21]
  apply map_mem_of_single (selectedLHTensorProjection21 S C) _
  intro v hv
  have hv' : (inc S).Path i j (FreeMonoid.toList v) ∧
      degree (g S) (FreeMonoid.toList v) = degree (g S) w :=
    (Finsupp.mem_supported k _).mp h hv
  change selectedLHTensorProjection21 S C (word (FreeMonoid.toList v)) ∈ _
  exact supported_imp (selectedLHTensorProjection_incidenceGrade21 S C hv'.1)
    (fun _ t => ⟨t.1.1,t.2.trans hv'.2⟩)

theorem selectedLHActualTransferredBarD_incidenceGrade21 {i j : Slot.{0}}
    {w : List S.labels.Label} (p : S.matrixIncidence.Path i j w) :
    selectedLHTransferredBarD21 S C (word w) ∈ Supported k
      (fun v : List S.labels.Label => S.matrixIncidence.Path i j v ∧
        degree S.labels.degree v = degree S.labels.degree w+1) := by
  let x := selectedLHTensorInclusion21 S C (word w)
  have hx := selectedLHTensorInclusion_incidenceGrade21 S C p
  have hg : x ∈ Homogeneous k (g S) (degree S.labels.degree w) :=
    supported_imp hx (fun _ t => t.2)
  have hp : selectedLHBinaryPerturbation21 S x ∈ Supported k ((inc S).Path i j) := by
    apply map_mem_of_single (selectedLHBinaryPerturbation21 S) _
    intro v hv
    have hv' : ((inc S).Path i j (FreeMonoid.toList v) ∧
        (FreeMonoid.toList v).length = w.length) ∧
        degree (g S) (FreeMonoid.toList v) = degree S.labels.degree w :=
      (Finsupp.mem_supported k _).mp hx hv
    change selectedLHBinaryPerturbation21 S (word (FreeMonoid.toList v)) ∈ _
    exact supported_imp (selectedLHBinaryPerturbation_path21 S hv'.1.1) (fun _ t => t.1)
  have hdeg : selectedLHBinaryPerturbation21 S x ∈ Supported k
      (fun v : List (Letter S) => degree (g S) v = degree S.labels.degree w+1) := by
    change selectedLHBinaryPerturbation21 S x ∈
      Homogeneous k (g S) (degree S.labels.degree w+1)
    exact (selectedLHActualBinaryForm21 S).grade hg
  have h := supported_inter hp hdeg
  change selectedLHPerturbedProjection21 S C (selectedLHBinaryPerturbation21 S x) ∈ _
  apply map_mem_of_single (selectedLHPerturbedProjection21 S C) _
  intro v hv
  have hv' : (inc S).Path i j (FreeMonoid.toList v) ∧
      degree (g S) (FreeMonoid.toList v) = degree S.labels.degree w+1 :=
    (Finsupp.mem_supported k _).mp h hv
  change selectedLHPerturbedProjection21 S C (word (FreeMonoid.toList v)) ∈ _
  exact supported_imp (selectedLHActualPerturbedProjection_incidenceGrade21 S C hv'.1)
    (fun _ t => ⟨t.1,t.2.trans hv'.2⟩)

#print axioms selectedLHActualDeltaH_integerGrade21
#print axioms selectedLHActualPerturbedProjection_incidenceGrade21
#print axioms selectedLHActualTransferredBarD_incidenceGrade21
end HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
end
