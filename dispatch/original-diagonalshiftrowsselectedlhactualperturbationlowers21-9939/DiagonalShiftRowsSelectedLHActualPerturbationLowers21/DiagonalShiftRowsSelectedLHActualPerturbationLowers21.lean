import HigherReconstruction.DiagonalShiftRowsNativeSelectedLHBarHomotopy21
import HigherReconstruction.DiagonalShiftRowsSelectedLHActualBinaryPerturbation21

/-! The original δH lowers the bar word filtration on the entire finite
word space. For this step a word can be broken: the proof uses its actual
marked insertion lengths and never reflects a path from a coordinate.
This is exactly the hypothesis of BarTriangular.power_kills for the
finite sum defining the perturbed projection. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
open ContactDescent.Small ContactDescent.Small.SelectedCells
open ContactDescent.Small.SelectedCells.FiniteTw
open DiagonalTower DiagonalClasses DiagonalEnriched
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped Classical TensorProduct

variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (C : UnitSDR S)

private theorem selectedLHShortListSum21 {V : Submodule k (Words k (Letter S))}
    (xs : List (Words k (Letter S))) (xm : ∀ x ∈ xs, x ∈ V) : xs.sum ∈ V := by
  induction xs with
  | nil => exact V.zero_mem
  | cons x xs ih =>
    exact V.add_mem (xm x List.mem_cons_self)
      (ih (fun y hy => xm y (List.mem_cons_of_mem _ hy)))

private theorem selectedLHProjectorShortWord21 (w : List (Letter S)) :
    expand (selectedLHProjectorRows21 S C) (word w) ∈
      Short k (Letter S) (w.length+1) := by
  let f : List (Letter S) → Letters k (Letter S) := selectedLHProjectorRows21 S C
  let u : Letters k (Letter S) →ₗ[k] Letters k (Letter S) := unary f
  have err : expand f (word w) - BarTriangular.diagonal u (word w) ∈ Short k (Letter S) w.length :=
    expand_diagonal_error f u (fun a => (unary_single f a).symm) w
  have dl : BarTriangular.diagonal u (word w) ∈ Short k (Letter S) (w.length+1) :=
    diagonal_short u (word_short w (Nat.lt_succ_self w.length))
  have e := (Short k (Letter S) (w.length+1)).add_mem (short_mono (Nat.le_succ _) err) dl
  rw [sub_add_cancel] at e
  exact e

private theorem selectedLHBarHomotopyShortWord21 (w : List (Letter S)) :
    selectedLHBarHomotopy21 S C (word w) ∈ Short k (Letter S) (w.length+1) := by
  rw [selectedLHBarHomotopy21, marked_word]
  apply selectedLHShortListSum21 S
  intro z hz
  obtain ⟨⟨l,u,r⟩,hs,rfl⟩ := List.mem_map.mp hz
  obtain ⟨flat,ne⟩ := mem_insertionSites.mp hs
  have ul : 1 ≤ u.length := by
    cases u with
    | nil => exact (ne rfl).elim
    | cons a u => simp
  have ll : parity (g S) (word l) ∈ Short k (Letter S) (l.length+1) := by
    rw [parity_word]
    exact Submodule.smul_mem _ _ (word_short l (Nat.lt_succ_self l.length))
  have mm : letter (selectedLHHomotopyRows21 S C u) ∈ Short k (Letter S) (u.length+1) :=
    short_mono (by omega) (letter_short _)
  have pr := selectedLHProjectorShortWord21 S C r
  have h := mul_short (l.length+u.length) r.length (mul_short l.length u.length ll mm) pr
  have len := congrArg List.length flat
  simp only [List.length_append] at len
  simpa only [markAt, len] using h

private theorem selectedLHBinaryPerturbationShortWord21 (w : List (Letter S)) :
    selectedLHBinaryPerturbation21 S (word w) ∈ Short k (Letter S) w.length := by
  rw [selectedLHBinaryPerturbation21, insertionBar_word]
  apply selectedLHShortListSum21 S
  intro z hz
  obtain ⟨⟨l,u,r⟩,hs,rfl⟩ := List.mem_map.mp hz
  have len := congrArg List.length (mem_insertionSites.mp hs).1
  simp only [List.length_append] at len
  by_cases hu : u.length = 2
  · have ll : word (k := k) l ∈ Short k (Letter S) (l.length+1) :=
      word_short l (Nat.lt_succ_self l.length)
    have rr : word (k := k) r ∈ Short k (Letter S) (r.length+1) :=
      word_short r (Nat.lt_succ_self r.length)
    have pp := mul_short (l.length+1) r.length
      (mul_short l.length 1 ll (letter_short (selectedLHBinaryPerturbationRows21 S u))) rr
    change koszulSign k (degree (g S) l) •
      (word l * letter (selectedLHBinaryPerturbationRows21 S u) * word r) ∈ _
    exact (Short k (Letter S) w.length).smul_mem _ (short_mono (by omega) pp)
  · have z : selectedLHBinaryPerturbationRows21 S u = 0 := by
      match u with
      | [] => rfl
      | [a] => rfl
      | [a,b] => exact (hu rfl).elim
      | a::b::c::u => rfl
    simp [insertAt, z]

theorem selectedLHActualProjectStep_lowers21 (n : ℕ) (x : Words k (Letter S))
    (hx : x ∈ Short k (Letter S) (n+1)) :
    ((selectedLHBinaryPerturbation21 S).comp (selectedLHBarHomotopy21 S C)) x ∈
      Short k (Letter S) n := by
  have hh : selectedLHBarHomotopy21 S C x ∈ Short k (Letter S) (n+1) := by
    apply map_mem_of_single (selectedLHBarHomotopy21 S C) x
    intro w hw
    have h := mem_short.mp hx w hw
    exact short_mono (Nat.succ_le_of_lt h)
      (selectedLHBarHomotopyShortWord21 S C (FreeMonoid.toList w))
  change selectedLHBinaryPerturbation21 S (selectedLHBarHomotopy21 S C x) ∈ _
  apply map_mem_of_single (selectedLHBinaryPerturbation21 S) _
  intro w hw
  have h := mem_short.mp hh w hw
  exact short_mono (Nat.le_of_lt_succ h)
    (selectedLHBinaryPerturbationShortWord21 S (FreeMonoid.toList w))

#print axioms selectedLHActualProjectStep_lowers21
end HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
end
