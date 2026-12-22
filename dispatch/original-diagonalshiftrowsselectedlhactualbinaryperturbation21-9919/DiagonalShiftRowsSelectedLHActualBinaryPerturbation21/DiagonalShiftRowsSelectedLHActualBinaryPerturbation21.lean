import HigherReconstruction.DiagonalShiftRowsSelectedLHSamePathLength21
import HigherReconstruction.DiagonalShiftRowsSelectedLHActualUnaryBar21

/-! The perturbation on the actual selected dg quiver is exactly its
negative binary row in the LH suspension. Each surviving output word
has the same endpoints and loses exactly one letter, so this is a
filtration-lowering input rather than an assumed transferred map. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
open ContactDescent.Small ContactDescent.Small.SelectedCells
open ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open DiagonalTower DiagonalClasses DiagonalEnriched
open scoped Classical TensorProduct

variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
  (S : ShiftRows D E T)

def selectedLHBinaryPerturbationRows21 : List (Letter S) → Letters k (Letter S)
  | [a,b] => -(raw S [a,b])
  | _ => 0

def selectedLHBinaryPerturbation21 : Words k (Letter S) →ₗ[k] Words k (Letter S) :=
  insertionBar (g S) (selectedLHBinaryPerturbationRows21 S)

theorem selectedLHRawRows_split21 :
    -(raw S) = selectedLHUnaryDifferentialRows21 S + selectedLHBinaryPerturbationRows21 S := by
  funext w
  match w with
  | [] => simp [raw, selectedLHUnaryDifferentialRows21, selectedLHBinaryPerturbationRows21]
  | [a] => simp [selectedLHUnaryDifferentialRows21, selectedLHBinaryPerturbationRows21]
  | [a,b] => simp [selectedLHUnaryDifferentialRows21, selectedLHBinaryPerturbationRows21]
  | a::b::c::w => simp [raw, selectedLHUnaryDifferentialRows21, selectedLHBinaryPerturbationRows21]

theorem selectedLHBinaryPerturbationRow_path21 {i j : Slot.{0}} {w : List (Letter S)}
    (p : (inc S).Path i j w) :
    letter (selectedLHBinaryPerturbationRows21 S w) ∈ Supported k
      (fun v : List (Letter S) => (inc S).Path i j v ∧ v.length+1 = w.length) := by
  match w with
  | [] => simp [selectedLHBinaryPerturbationRows21]
  | [a] => simp [selectedLHBinaryPerturbationRows21]
  | [a,b] =>
      refine supported_imp (word_slot (selectedLHBinaryPerturbationRows21 S [a,b])) ?_
      rintro _ ⟨c,hc,rfl⟩
      have hh : c ∈ (raw S [a,b]).support := by
        simpa only [selectedLHBinaryPerturbationRows21, Finsupp.support_neg] using hc
      obtain ⟨hi,hj⟩ := raw_incident S p c hh
      exact ⟨.cons hi hj (.nil _), rfl⟩
  | a::b::c::w => simp [selectedLHBinaryPerturbationRows21]

theorem selectedLHBinaryPerturbation_path21 {i j : Slot.{0}} {w : List (Letter S)}
    (p : (inc S).Path i j w) :
    selectedLHBinaryPerturbation21 S (word w) ∈ Supported k
      (fun v : List (Letter S) => (inc S).Path i j v ∧ v.length+1 = w.length) := by
  rw [selectedLHBinaryPerturbation21, insertion_eq_marked]
  exact selectedMarkedPathDrop21 S LinearMap.id
    (fun q => supported_word ⟨q,rfl⟩) (selectedLHBinaryPerturbationRows21 S) 1
    (fun q => selectedLHBinaryPerturbationRow_path21 S q) p

theorem selectedLHBinaryPerturbation_single21 (a : Letter S) :
    selectedLHBinaryPerturbation21 S (word [a]) = 0 := by
  have h : insertionSites ([a] : List (Letter S)) = [([], [a], [])] := rfl
  rw [selectedLHBinaryPerturbation21, insertionBar_word, h]
  simp [insertAt, selectedLHBinaryPerturbationRows21]

#print axioms selectedLHRawRows_split21
#print axioms selectedLHBinaryPerturbationRow_path21
#print axioms selectedLHBinaryPerturbation_path21
#print axioms selectedLHBinaryPerturbation_single21
end HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
end
