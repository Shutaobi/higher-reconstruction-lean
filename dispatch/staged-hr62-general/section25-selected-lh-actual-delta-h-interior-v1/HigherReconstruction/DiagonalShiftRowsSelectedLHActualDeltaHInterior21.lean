import HigherReconstruction.DiagonalShiftRowsSelectedLHActualBinaryInterior21
import HigherReconstruction.DiagonalShiftRowsSelectedLHActualHomotopyDistinguishedPath21
import HigherReconstruction.DiagonalShiftRowsSelectedLHActualPerturbationIncidence21

/-! For an interior occurrence, the full original δH still contains the
same marked unit. The nonempty sides come from H retaining the two
lengths, not from assuming the marker is unique. In arity at least three
the genuine remaining words have length at least two. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
open ContactDescent.Small ContactDescent.Small.SelectedCells
open ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open DiagonalTower DiagonalClasses DiagonalEnriched
open scoped Classical TensorProduct

variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (C : UnitSDR S)

private theorem selectedLHActualContainsUnitProduct21 (u : Slot.{0})
    (x y : Words k (Letter S)) :
    x * word [one S u] * y ∈ Supported k (fun v => one S u ∈ v) := by
  have mark : word (k:=k) [one S u] ∈ Supported k (fun v => one S u ∈ v) :=
    supported_word (by simp)
  have left : x * word [one S u] ∈ Supported k (fun v => one S u ∈ v) :=
    supported_mul (supported_any x) mark (fun a _ _ h => List.mem_append_right a h)
  exact supported_mul left (supported_any y) (fun _ b h _ => List.mem_append_left b h)

theorem selectedLHActualBinaryInterior_keepsMarker21 {i u j : Slot.{0}}
    {l r : List (Letter S)} (p : (inc S).Path i u l) (q : (inc S).Path u j r)
    (hl : l ≠ []) (hr : r ≠ []) :
    selectedLHBinaryPerturbation21 S (word ((l++[one S u])++r)) ∈
      Supported k (fun v => one S u ∈ v) := by
  rw [selectedLHActualBinaryWordInteriorUnit21 S p q hl hr]
  refine (Supported k (fun v => one S u ∈ v)).add_mem
    (selectedLHActualContainsUnitProduct21 S u _ _) ?_
  rw [parity_word, word_append, smul_mul_assoc]
  exact (Supported k (fun v => one S u ∈ v)).smul_mem _
    (selectedLHActualContainsUnitProduct21 S u _ _)

theorem selectedLHActualDeltaHInterior_keepsMarker21 {i u j : Slot.{0}}
    {l r : List (Letter S)} (p : (inc S).Path i u l) (q : (inc S).Path u j r)
    (hl : l ≠ []) (hr : r ≠ []) :
    selectedLHProjectPerturbationStep21 S C (word ((l++[one S u])++r)) ∈
      Supported k (fun v => one S u ∈ v) := by
  have hp := selectedLHBarHomotopy_distinguishedPath21 S C p q
  change selectedLHBinaryPerturbation21 S
    (selectedLHBarHomotopy21 S C (word ((l++[one S u])++r))) ∈ _
  apply map_mem_of_single (selectedLHBinaryPerturbation21 S) _
  intro v hv
  have h : selectedLHDistinguishedPath21 S i u j l.length r.length (FreeMonoid.toList v) :=
    (Finsupp.mem_supported k _).mp hp hv
  obtain ⟨a,b,pa,pb,ha,hb,hv⟩ := h
  have nha : a ≠ [] := by
    intro e
    exact hl (List.length_eq_zero_iff.mp (ha.symm.trans (congrArg List.length e)))
  have nhb : b ≠ [] := by
    intro e
    exact hr (List.length_eq_zero_iff.mp (hb.symm.trans (congrArg List.length e)))
  change selectedLHBinaryPerturbation21 S (word (FreeMonoid.toList v)) ∈ _
  rw [hv]
  exact selectedLHActualBinaryInterior_keepsMarker21 S pa pb nha nhb

theorem selectedLHActualDeltaHInterior_retained21 {i u j : Slot.{0}}
    {l r : List (Letter S)} (p : (inc S).Path i u l) (q : (inc S).Path u j r)
    (hl : l ≠ []) (hr : r ≠ []) :
    selectedLHProjectPerturbationStep21 S C (word ((l++[one S u])++r)) ∈
      Supported k (fun v => ((inc S).Path i j v ∧ one S u ∈ v) ∧
        (2 ≤ v.length ∧ v.length < ((l++[one S u])++r).length)) := by
  have pu : (inc S).Path u u [one S u] := .cons rfl rfl (.nil _)
  have pw := path_join (path_join p pu) q
  have h := supported_inter (selectedLHActualDeltaH_pathDrop21 S C pw)
    (selectedLHActualDeltaHInterior_keepsMarker21 S C p q hl hr)
  have pl := List.length_pos_iff.mpr hl
  have pr := List.length_pos_iff.mpr hr
  refine supported_imp h (fun v h => ⟨⟨h.1.1,h.2⟩,?_⟩)
  have he := h.1.2
  simp only [List.length_append, List.length_cons, List.length_nil] at he ⊢
  omega

#print axioms selectedLHActualBinaryInterior_keepsMarker21
#print axioms selectedLHActualDeltaHInterior_keepsMarker21
#print axioms selectedLHActualDeltaHInterior_retained21
end HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
end
