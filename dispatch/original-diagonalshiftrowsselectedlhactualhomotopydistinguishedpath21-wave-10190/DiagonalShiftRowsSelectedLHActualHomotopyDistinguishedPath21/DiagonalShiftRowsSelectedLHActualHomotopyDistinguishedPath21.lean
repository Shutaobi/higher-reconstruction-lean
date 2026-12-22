import HigherReconstruction.DiagonalShiftRowsSelectedLHActualHomotopyAppend21
import HigherReconstruction.DiagonalShiftRowsSelectedLHActualHomotopyPath21
import HigherReconstruction.DiagonalShiftRowsSelectedLHActualUnitRead21

/-! Keep the particular occurrence of the literal unit in a composable
path. The original H marks only one letter. It kills the distinguished
unit itself, and the actual right projector fixes that unit when the mark
is to the left. The left and right lengths are retained separately. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
open ContactDescent.Small ContactDescent.Small.SelectedCells
open ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open DiagonalTower DiagonalClasses DiagonalEnriched
open scoped Classical TensorProduct

variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (C : UnitSDR S)

private theorem selectedLHBarHomotopy_singleUnitZero21 (i : Slot.{0}) :
    selectedLHBarHomotopy21 S C (word [one S i]) = 0 := by
  have h : selectedLHBarHomotopy21 S C 1 = 0 := BarMarked.marked_one _ _ _
  rw [selectedLHBarHomotopy_wordCons21, selectedLHActualHomotopyUnitRow21, word_nil,
    h, map_zero, zero_mul, mul_zero, add_zero]

private theorem selectedLHProjectorBar_singleUnit21 (i : Slot.{0}) :
    expand (selectedLHProjectorRows21 S C) (word [one S i]) = word [one S i] := by
  rw [expand_singleton, selectedLHActualProjectorUnitRow21, letter_single, one_smul]

private theorem selectedLHParityBar_singleUnit21 (i : Slot.{0}) :
    parity (g S) (word [one S i] : Words k (Letter S)) = -word [one S i] := by
  have e : degree (g S) [one S i] = -1 := by
    change (0 : ℤ)-1+0 = -1
    omega
  have z : koszulSign k (-1) = -1 := by
    unfold koszulSign
    rw [if_neg (by decide)]
  rw [parity_word, e, z, neg_one_smul]

theorem selectedLHBarHomotopy_leftUnit21 (i : Slot.{0}) (r : List (Letter S)) :
    selectedLHBarHomotopy21 S C (word (one S i::r)) =
      -(word [one S i] * selectedLHBarHomotopy21 S C (word r)) := by
  change selectedLHBarHomotopy21 S C (word ([one S i]++r)) = _
  rw [selectedLHBarHomotopy_wordAppend21, selectedLHBarHomotopy_singleUnitZero21,
    selectedLHParityBar_singleUnit21, zero_mul, zero_add, neg_mul]

theorem selectedLHBarHomotopy_rightUnit21 (i : Slot.{0}) (l : List (Letter S)) :
    selectedLHBarHomotopy21 S C (word (l++[one S i])) =
      selectedLHBarHomotopy21 S C (word l) * word [one S i] := by
  rw [selectedLHBarHomotopy_wordAppend21, selectedLHProjectorBar_singleUnit21,
    selectedLHBarHomotopy_singleUnitZero21, mul_zero, add_zero]

theorem selectedLHBarHomotopy_throughUnit21 (i : Slot.{0}) (l r : List (Letter S)) :
    selectedLHBarHomotopy21 S C (word ((l++[one S i])++r)) =
      selectedLHBarHomotopy21 S C (word l) * word [one S i] *
          expand (selectedLHProjectorRows21 S C) (word r) +
      parity (g S) (word (l++[one S i])) * selectedLHBarHomotopy21 S C (word r) := by
  rw [selectedLHBarHomotopy_wordAppend21 S C (l++[one S i]) r,
    selectedLHBarHomotopy_rightUnit21 S C i l]

/-- The indicated occurrence sits between the actual Hom paths; no
condition of unique occurrence of the unit is imposed on the word. -/
def selectedLHDistinguishedPath21 (i u j : Slot.{0}) (p q : ℕ) (w : List (Letter S)) : Prop :=
  ∃ l r, (inc S).Path i u l ∧ (inc S).Path u j r ∧ l.length = p ∧ r.length = q ∧
    w = (l++[one S u])++r

private theorem selectedLHTrueMarkerProduct21 {i u j : Slot.{0}} {p q : ℕ}
    {x y : Words k (Letter S)}
    (hx : x ∈ SelectedPathLength21 S i u p)
    (hy : y ∈ SelectedPathLength21 S u j q) :
    x * word [one S u] * y ∈ Supported k (selectedLHDistinguishedPath21 S i u j p q) := by
  have hu : word [one S u] ∈ Supported k (fun v : List (Letter S) => v = [one S u]) :=
    supported_word rfl
  have hm : x * word [one S u] ∈ Supported k (fun v : List (Letter S) =>
      ∃ a, (inc S).Path i u a ∧ a.length = p ∧ v = a++[one S u]) := by
    apply supported_mul hx hu
    intro a b ha hb
    exact ⟨a,ha.1,ha.2,congrArg (List.append a) hb⟩
  apply supported_mul hm hy
  intro a b ha hb
  obtain ⟨l,hl,hlen,rfl⟩ := ha
  exact ⟨l,b,hl,hb.1,hlen,hb.2,rfl⟩

theorem selectedLHBarHomotopy_distinguishedPath21 {i u j : Slot.{0}}
    {l r : List (Letter S)} (p : (inc S).Path i u l) (q : (inc S).Path u j r) :
    selectedLHBarHomotopy21 S C (word ((l++[one S u])++r)) ∈
      Supported k (selectedLHDistinguishedPath21 S i u j l.length r.length) := by
  rw [selectedLHBarHomotopy_throughUnit21]
  refine (Supported k (selectedLHDistinguishedPath21 S i u j l.length r.length)).add_mem ?_ ?_
  · exact selectedLHTrueMarkerProduct21 S (selectedLHBarHomotopy_path21 S C p)
      (selectedLHProjectorBar_path21 S C q)
  · rw [parity_word, word_append, smul_mul_assoc]
    exact (Supported k (selectedLHDistinguishedPath21 S i u j l.length r.length)).smul_mem _
      (selectedLHTrueMarkerProduct21 S (supported_word ⟨p,rfl⟩)
        (selectedLHBarHomotopy_path21 S C q))

#print axioms selectedLHBarHomotopy_leftUnit21
#print axioms selectedLHBarHomotopy_rightUnit21
#print axioms selectedLHBarHomotopy_throughUnit21
#print axioms selectedLHBarHomotopy_distinguishedPath21
end HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
end
