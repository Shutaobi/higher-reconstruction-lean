import HigherReconstruction.DiagonalShiftRowsNativeSelectedLHBarHomotopy21

/-! The actual mixed projector has degree zero and the actual LH
relative homotopy has degree -1. Check each homogeneous word in its
own signed prefix and keep the original h and ip on the same slots. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
open ContactDescent.Small ContactDescent.Small.SelectedCells
open ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open DiagonalTower DiagonalClasses DiagonalEnriched
open scoped Classical TensorProduct

variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
  (S : ShiftRows D E T) (C : UnitSDR S)

theorem selectedLHProjectorRows_grade21 (w : List (Letter S)) (ne : w ≠ [])
    (a : Letter S) (ha : a ∈ (selectedLHProjectorRows21 S C w).support) :
    g S a = degree (g S) w := by
  cases w with
  | nil => exact (ne rfl).elim
  | cons b w =>
      cases w with
      | nil =>
          rcases b with ⟨⟨i,j⟩,n,b⟩
          have e := (encode_typed S i j n
            (C.inc i j n (C.proj i j n (B S i j n b))) a ha).2
          simpa only [degree, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, add_zero, g] using e
      | cons b' w => simp [selectedLHProjectorRows21] at ha

theorem selectedLHHomotopyRows_grade21 (w : List (Letter S)) (ne : w ≠ [])
    (a : Letter S) (ha : a ∈ (selectedLHHomotopyRows21 S C w).support) :
    g S a = degree (g S) w - 1 := by
  cases w with
  | nil => exact (ne rfl).elim
  | cons b w =>
      cases w with
      | nil =>
          rcases b with ⟨⟨i,j⟩,n,b⟩
          let x : (Ch S i j).X (n-1+1) :=
            (sub_add_cancel n (1 : ℤ)).symm ▸ B S i j n b
          have e := (encode_typed S i j (n-1) (C.h i j (n-1) x) a ha).2
          simpa only [degree, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, add_zero, g] using e
      | cons b' w => simp [selectedLHHomotopyRows21] at ha

private theorem selectedLHGradeSumMem21 {V : Submodule k (Words k (Letter S))}
    (xs : List (Words k (Letter S))) (m : ∀ x ∈ xs, x ∈ V) : xs.sum ∈ V := by
  induction xs with
  | nil => exact V.zero_mem
  | cons x xs ih =>
      exact V.add_mem (m x (by simp))
        (ih (fun y hy => m y (List.mem_cons_of_mem _ hy)))

theorem selectedLHBarHomotopy_wordGrade21 (w : List (Letter S)) :
    selectedLHBarHomotopy21 S C (word w) ∈ Homogeneous k (g S) (degree (g S) w - 1) := by
  rw [selectedLHBarHomotopy21, marked_word]
  apply selectedLHGradeSumMem21 S
  intro z hz
  obtain ⟨⟨l,u,r⟩,hs,rfl⟩ := List.mem_map.mp hz
  obtain ⟨flat,ne⟩ := mem_insertionSites.mp hs
  have left : parity (g S) (word l) ∈ Homogeneous k (g S) (degree (g S) l) := by
    rw [parity_word]
    exact Submodule.smul_mem _ _ (word_grade (g S) l)
  have mid := letter_grade (selectedLHHomotopyRows_grade21 S C u ne)
  have right := expand_word_grade (selectedLHProjectorRows21 S C) (g S) (g S)
    (selectedLHProjectorRows_grade21 S C) r
  have h := grade_mul (grade_mul left mid) right
  have e : degree (g S) l + (degree (g S) u - 1) + degree (g S) r =
      degree (g S) w - 1 := by
    have eq := congrArg (degree (g S)) flat
    simp only [degree_append] at eq
    omega
  simpa only [markAt, e] using h

theorem selectedLHBarHomotopy_parity21 :
    (parity (g S)).comp (selectedLHBarHomotopy21 S C) =
      -((selectedLHBarHomotopy21 S C).comp (parity (g S))) := by
  apply HHBarMap.ext_word
  intro w
  simp only [LinearMap.comp_apply, LinearMap.neg_apply]
  rw [parity_grade (selectedLHBarHomotopy_wordGrade21 S C w), parity_word, map_smul]
  have s : koszulSign k (degree (g S) w - 1) = -koszulSign k (degree (g S) w) := by
    rw [sub_eq_add_neg, BarMarked.koszulSign_add]
    have e : koszulSign k (-1) = -1 := by
      unfold koszulSign
      rw [if_neg (by decide)]
    rw [e, mul_neg_one]
  rw [s, neg_smul]

#print axioms selectedLHProjectorRows_grade21
#print axioms selectedLHHomotopyRows_grade21
#print axioms selectedLHBarHomotopy_wordGrade21
#print axioms selectedLHBarHomotopy_parity21
end HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
end
