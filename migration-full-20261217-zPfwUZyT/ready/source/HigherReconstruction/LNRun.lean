import HigherReconstruction.LNDetect
/-! Expand a list of actual matrix entries into tensor words before
evaluating the Taylor row. Keeping the words permits the use of the
all-arity chain equation with the same finite matrix contraction. -/

noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped Classical TensorProduct
universe u v w z
variable {k : Type u} [Field k] {A : Type v} {B : Type w} {N : ℕ}
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 5400

def run : List (Mat k A N) → WMat k A N
  | [] => fun i j => if i=j then 1 else 0
  | z :: w => fun i j => ∑ v, letter (z i v) * run w v j

theorem run_replicate (δ : Mat k A N) (n : ℕ) : run (List.replicate n δ) = layer δ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,run,ih,layer]

theorem run_append (l r : List (Mat k A N)) (i j : Fin N) :
    run (l ++ r) i j = ∑ a, run l i a * run r a j := by
  induction l generalizing i with
  | nil =>
    rw [List.nil_append,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [run]
    · intro a _ h
      simp [run,Ne.symm h]
  | cons z l ih =>
    simp only [List.cons_append,run,ih,Finset.sum_mul,Finset.mul_sum,mul_assoc]
    rw [Finset.sum_comm]

theorem run_eval (m : Ops k A) (m0 : m [] = 0)
    (l : List (Mat k A N)) (i j : Fin N) (w : List A) :
    taylor m (word w * run l i j) = contract m l i j w := by
  induction l generalizing i w with
  | nil =>
    simp only [run,contract]
    by_cases e : i=j
    · simp only [e,if_true,mul_one,taylor_word]
      cases w <;> simp [m0]
    · simp [e]
  | cons z l ih =>
    simp only [run,Finset.mul_sum,map_sum,contract,prepend,ih]

theorem run_between (l r : List (Mat k A N)) (x : Mat k A N) (i j : Fin N) :
    run (l ++ [x] ++ r) i j = ∑ a, ∑ b, run l i a * letter (x a b) * run r b j := by
  rw [List.append_assoc,List.singleton_append,run_append]
  simp only [run,Finset.mul_sum,mul_assoc]

#print axioms run_eval
#print axioms run_between

end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
end
