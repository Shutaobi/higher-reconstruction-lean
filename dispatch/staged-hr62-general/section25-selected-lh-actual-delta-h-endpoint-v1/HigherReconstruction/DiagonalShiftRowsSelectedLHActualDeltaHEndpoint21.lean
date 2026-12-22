import HigherReconstruction.DiagonalShiftRowsSelectedLHActualBinaryEndpoint21
import HigherReconstruction.DiagonalShiftRowsSelectedLHActualHomotopyDistinguishedPath21
import HigherReconstruction.DiagonalShiftRowsSelectedLHActualHomotopyParity21

/-! The literal endpoint correction of the actual δH. First extend each
binary endpoint identity by linearity on the same native supported path
space. The extra parity at the right endpoint comes from the actual
degree -1 of H. No degenerate invariance of δ is asserted. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
open ContactDescent.Small ContactDescent.Small.SelectedCells
open ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open DiagonalTower DiagonalClasses DiagonalEnriched
open scoped Classical TensorProduct

variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (C : UnitSDR S)

theorem selectedLHActualBinaryLeftUnitLinear21 {i j : Slot.{0}} {x : Words k (Letter S)}
    (hx : x ∈ Supported k (fun w : List (Letter S) => (inc S).Path i j w ∧ w ≠ [])) :
    selectedLHBinaryPerturbation21 S (word [one S i] * x) =
      x - word [one S i] * selectedLHBinaryPerturbation21 S x := by
  let u : Words k (Letter S) := word [one S i]
  let d : Words k (Letter S) →ₗ[k] Words k (Letter S) := selectedLHBinaryPerturbation21 S
  let f := d.comp (BarMarked.leftMul u) - (LinearMap.id - (BarMarked.leftMul u).comp d)
  have v : f x = 0 := by
    apply BarVariation.linear_kill f _ hx
    intro w h
    cases w with
    | nil => exact (h.2 rfl).elim
    | cons a w =>
        have hi : (inc S).source a = i := by
          cases h.1 with
          | cons hs _ _ => exact hs
        have step := selectedLHActualBinaryWordLeftUnit21 S a w
        rw [hi] at step
        change d (word [one S i] * word (a::w)) -
          (word (a::w) - word [one S i] * d (word (a::w))) = 0
        rw [← word_append [one S i] (a::w)]
        exact sub_eq_zero.mpr step
  change d (u * x) - (x - u * d x) = 0 at v
  exact sub_eq_zero.mp v

theorem selectedLHActualBinaryRightUnitLinear21 {i j : Slot.{0}} {p : ℤ}
    {x : Words k (Letter S)}
    (hx : x ∈ Supported k (fun w : List (Letter S) =>
      (inc S).Path i j w ∧ w ≠ [] ∧ degree (g S) w = p)) :
    selectedLHBinaryPerturbation21 S (x * word [one S j]) =
      selectedLHBinaryPerturbation21 S x * word [one S j] - koszulSign k p • x := by
  let u : Words k (Letter S) := word [one S j]
  let d : Words k (Letter S) →ₗ[k] Words k (Letter S) := selectedLHBinaryPerturbation21 S
  let f := d.comp (BarMarked.rightMul u) -
    ((BarMarked.rightMul u).comp d - koszulSign k p • LinearMap.id)
  have v : f x = 0 := by
    apply BarVariation.linear_kill f _ hx
    intro w h
    cases w using List.reverseRecOn with
    | nil => exact (h.2.1 rfl).elim
    | append_singleton l a =>
        obtain ⟨z,_,t⟩ := Composable.cut h.1
        have hj : (inc S).target a = j := by
          cases t with
          | cons _ ht t =>
              cases t
              exact ht
        have step := selectedLHActualBinaryWordRightUnit21 S l a
        rw [hj, h.2.2] at step
        change d (word (l++[a]) * word [one S j]) -
          (d (word (l++[a])) * word [one S j] - koszulSign k p • word (l++[a])) = 0
        rw [← word_append (l++[a]) [one S j]]
        exact sub_eq_zero.mpr step
  change d (x * u) - (d x * u - koszulSign k p • x) = 0 at v
  exact sub_eq_zero.mp v

theorem selectedLHActualDeltaHLeftUnit21 {i j : Slot.{0}} {w : List (Letter S)}
    (p : (inc S).Path i j w) (ne : w ≠ []) :
    selectedLHProjectPerturbationStep21 S C (word (one S i::w)) =
      word [one S i] * selectedLHProjectPerturbationStep21 S C (word w) -
        selectedLHBarHomotopy21 S C (word w) := by
  have h : selectedLHBarHomotopy21 S C (word w) ∈
      Supported k (fun v : List (Letter S) => (inc S).Path i j v ∧ v ≠ []) := by
    apply supported_imp (selectedLHBarHomotopy_path21 S C p)
    intro v hv
    refine ⟨hv.1,?_⟩
    intro e
    subst v
    exact ne (List.length_eq_zero_iff.mp hv.2.symm)
  change selectedLHBinaryPerturbation21 S (selectedLHBarHomotopy21 S C (word (one S i::w))) =
    word [one S i] * selectedLHBinaryPerturbation21 S (selectedLHBarHomotopy21 S C (word w)) -
      selectedLHBarHomotopy21 S C (word w)
  rw [selectedLHBarHomotopy_leftUnit21, map_neg, selectedLHActualBinaryLeftUnitLinear21 S h, neg_sub]

theorem selectedLHActualDeltaHRightUnit21 {i j : Slot.{0}} {w : List (Letter S)}
    (p : (inc S).Path i j w) (ne : w ≠ []) :
    selectedLHProjectPerturbationStep21 S C (word (w++[one S j])) =
      selectedLHProjectPerturbationStep21 S C (word w) * word [one S j] +
        koszulSign k (degree (g S) w) • selectedLHBarHomotopy21 S C (word w) := by
  have gH : selectedLHBarHomotopy21 S C (word w) ∈
      Supported k (fun v : List (Letter S) => degree (g S) v = degree (g S) w-1) :=
    selectedLHBarHomotopy_wordGrade21 S C w
  have h : selectedLHBarHomotopy21 S C (word w) ∈ Supported k (fun v : List (Letter S) =>
      (inc S).Path i j v ∧ v ≠ [] ∧ degree (g S) v = degree (g S) w-1) := by
    apply supported_imp (supported_inter (selectedLHBarHomotopy_path21 S C p) gH)
    intro v hv
    refine ⟨hv.1.1,?_,hv.2⟩
    intro e
    subst v
    exact ne (List.length_eq_zero_iff.mp hv.1.2.symm)
  have s : koszulSign k (degree (g S) w - 1) = -koszulSign k (degree (g S) w) := by
    have e : koszulSign k (-1) = -1 := by
      unfold koszulSign
      rw [if_neg (by decide)]
    rw [sub_eq_add_neg, BarMarked.koszulSign_add, e, mul_neg_one]
  change selectedLHBinaryPerturbation21 S (selectedLHBarHomotopy21 S C (word (w++[one S j]))) =
    selectedLHBinaryPerturbation21 S (selectedLHBarHomotopy21 S C (word w)) * word [one S j] +
      koszulSign k (degree (g S) w) • selectedLHBarHomotopy21 S C (word w)
  rw [selectedLHBarHomotopy_rightUnit21, selectedLHActualBinaryRightUnitLinear21 S h,
    s, neg_smul, sub_neg_eq_add]

#print axioms selectedLHActualBinaryLeftUnitLinear21
#print axioms selectedLHActualBinaryRightUnitLinear21
#print axioms selectedLHActualDeltaHLeftUnit21
#print axioms selectedLHActualDeltaHRightUnit21
end HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
end
