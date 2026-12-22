import HigherReconstruction.DiagonalSelectedTwists
import HigherReconstruction.DiagonalSelectedBarArrow
import HigherReconstruction.HHBarMap
/-! Finite strictly triangular paths, before Taylor evaluation. No
completion is involved. Paths follow the original row-to-column order. -/

noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped Classical TensorProduct
universe u v w z
variable {k : Type u} [Field k] {A : Type v} {B : Type w} {N : ℕ}
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 5400

def Upper (δ : Mat k A N) : Prop := ∀ i j, j ≤ i → δ i j = 0

abbrev WMat (k : Type u) [Field k] (A : Type v) (N : ℕ) :=
  Fin N → Fin N → Words k A

def layer (δ : Mat k A N) : ℕ → WMat k A N
  | 0 => fun i j => if i = j then 1 else 0
  | n+1 => fun i j => ∑ v, letter (δ i v) * layer δ n v j

def paths (δ : Mat k A N) (i j : Fin N) : Words k A :=
  ∑ n ∈ Finset.range N, layer δ n i j

variable (δ : Mat k A N)

theorem layer_stop (h : Upper δ) (n : ℕ) (i j : Fin N)
    (q : j.val < i.val + n) : layer δ n i j = 0 := by
  induction n generalizing i with
  | zero => exact if_neg (by intro e; subst i; omega)
  | succ n ih =>
    rw [layer]
    apply Finset.sum_eq_zero
    intro v _
    by_cases hv : v ≤ i
    · rw [h _ _ hv,map_zero,zero_mul]
    · rw [ih v (by omega),mul_zero]

theorem lower (h : Upper δ) (i j : Fin N) (q : j < i) :
    paths δ i j = 0 := by
  exact Finset.sum_eq_zero (fun n _ => layer_stop δ h n _ _ (by omega))

theorem diag (h : Upper δ) (i : Fin N) : paths δ i i = 1 := by
  unfold paths
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt))]
  · simp [layer]
  · intro n _ hn
    exact layer_stop δ h n _ _ (by omega)

theorem step (h : Upper δ) (i j : Fin N) :
    paths δ i j = (if i = j then 1 else 0) + ∑ v, letter (δ i v) * paths δ v j := by
  have hn : layer δ N i j = 0 := layer_stop δ h N i j (by omega)
  have p := Finset.sum_range_succ' (fun n => layer δ n i j) N
  rw [Finset.sum_range_succ,hn,add_zero,add_comm (∑ n ∈ Finset.range N, layer δ (n+1) i j)] at p
  rw [paths,p]
  simp only [layer,paths,Finset.mul_sum]
  rw [Finset.sum_comm]

/-- An actual mixed Taylor row, with possibly different input/output
alphabets. -/
def image (F : List A → Letters k B) (δ : Mat k A N) : Mat k B N :=
  fun i j => taylor F (paths δ i j)

theorem image_upper (F : List A → Letters k B) (h : Upper δ) : Upper (image F δ) := by
  intro i j le
  rcases le.eq_or_lt with rfl | lt
  · rw [image,diag δ h,← word_nil,taylor_word]
  · rw [image,lower δ h i j lt,map_zero]

#print axioms step
#print axioms image_upper

end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
end
