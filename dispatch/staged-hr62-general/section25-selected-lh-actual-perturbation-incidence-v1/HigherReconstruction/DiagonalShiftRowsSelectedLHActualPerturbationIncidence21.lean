import HigherReconstruction.DiagonalShiftRowsSelectedLHActualTensorIncidence21
import HigherReconstruction.DiagonalShiftRowsSelectedLHActualHomotopyPath21

/-! The actual δH on the original composable path, not merely the
global filtration: it retains both endpoints and loses exactly one
letter. It vanishes on a genuine singleton. This also restricts the
original finite resolvent sum to the same incident endpoints. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
open ContactDescent.Small ContactDescent.Small.SelectedCells
open ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open DiagonalTower DiagonalClasses DiagonalEnriched
open scoped Classical TensorProduct

variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (C : UnitSDR S)

theorem selectedLHActualDeltaH_pathDrop21 {i j : Slot.{0}} {w : List (Letter S)}
    (p : (inc S).Path i j w) :
    selectedLHProjectPerturbationStep21 S C (word w) ∈
      Supported k (fun v : List (Letter S) => (inc S).Path i j v ∧ v.length+1 = w.length) := by
  have hp := selectedLHBarHomotopy_path21 S C p
  change selectedLHBinaryPerturbation21 S (selectedLHBarHomotopy21 S C (word w)) ∈ _
  apply map_mem_of_single (selectedLHBinaryPerturbation21 S) _
  intro v hv
  have t : (inc S).Path i j (FreeMonoid.toList v) ∧
      (FreeMonoid.toList v).length = w.length := (Finsupp.mem_supported k _).mp hp hv
  change selectedLHBinaryPerturbation21 S (word (FreeMonoid.toList v)) ∈ _
  exact supported_imp (selectedLHBinaryPerturbation_path21 S t.1)
    (fun _ h => ⟨h.1,h.2.trans t.2⟩)

theorem selectedLHActualDeltaH_singletonZero21 (a : Letter S) :
    selectedLHProjectPerturbationStep21 S C (word [a]) = 0 := by
  have p : (inc S).Path ((inc S).source a) ((inc S).target a) [a] :=
    .cons rfl rfl (.nil _)
  have hp : selectedLHBarHomotopy21 S C (word [a]) ∈
      Supported k (fun v : List (Letter S) => v.length = 1) :=
    supported_imp (selectedLHBarHomotopy_path21 S C p) (fun _ h => h.2)
  change selectedLHBinaryPerturbation21 S (selectedLHBarHomotopy21 S C (word [a])) = 0
  apply BarVariation.linear_kill (selectedLHBinaryPerturbation21 S) _ hp
  intro v hv
  obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp hv
  exact selectedLHBinaryPerturbation_single21 S b

theorem selectedLHActualDeltaH_incidenceLinear21 {i j : Slot.{0}}
    {x : Words k (Letter S)} (hx : x ∈ Supported k ((inc S).Path i j)) :
    selectedLHProjectPerturbationStep21 S C x ∈ Supported k ((inc S).Path i j) := by
  apply map_mem_of_single (selectedLHProjectPerturbationStep21 S C) _
  intro v hv
  have p : (inc S).Path i j (FreeMonoid.toList v) := (Finsupp.mem_supported k _).mp hx hv
  change selectedLHProjectPerturbationStep21 S C (word (FreeMonoid.toList v)) ∈ _
  exact supported_imp (selectedLHActualDeltaH_pathDrop21 S C p) (fun _ h => h.1)

theorem selectedLHPerturbedProjection_incidence21 {i j : Slot.{0}} {w : List (Letter S)}
    (p : (inc S).Path i j w) :
    selectedLHPerturbedProjection21 S C (word w) ∈ Supported k (S.matrixIncidence.Path i j) := by
  have hg : geometric (selectedLHProjectPerturbationStep21 S C) (w.length+1) (word w) ∈
      Supported k ((inc S).Path i j) :=
    geom_invariant _ _ (fun _ hx => selectedLHActualDeltaH_incidenceLinear21 S C hx) _
      (supported_word p)
  rw [selectedLHPerturbedProjection_word21]
  apply map_mem_of_single (selectedLHTensorProjection21 S C) _
  intro v hv
  have q : (inc S).Path i j (FreeMonoid.toList v) := (Finsupp.mem_supported k _).mp hg hv
  change selectedLHTensorProjection21 S C (word (FreeMonoid.toList v)) ∈ _
  exact supported_imp (selectedLHTensorProjection_incidenceGrade21 S C q) (fun _ h => h.1.1)

#print axioms selectedLHActualDeltaH_pathDrop21
#print axioms selectedLHActualDeltaH_singletonZero21
#print axioms selectedLHActualDeltaH_incidenceLinear21
#print axioms selectedLHPerturbedProjection_incidence21
end HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
end
