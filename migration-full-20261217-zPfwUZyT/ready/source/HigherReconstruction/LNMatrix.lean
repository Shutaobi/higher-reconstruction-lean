import HigherReconstruction.LNRun
import HigherReconstruction.LNRead
/-! The same one- and two-marked tensor expressions read the exact
selected differential and product, with the original finite bound N. -/

noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped Classical TensorProduct
universe u v w z
variable {k : Type u} [Field k] {A : Type v} {B : Type w} {N : ℕ}
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 5400

theorem sandwich_sum (δ : Mat k A N) (x : Mat k A N) (p : ℕ → WMat k A N) (i j : Fin N) :
    sandwich (paths δ) x (fun v w => ∑ n ∈ Finset.range N, p n v w) i j =
      ∑ r ∈ Finset.range N, ∑ s ∈ Finset.range N,
        sandwich (layer δ r) x (p s) i j := by
  simp only [sandwich,paths,Finset.sum_mul]
  simp only [Finset.mul_sum]
  conv_lhs =>
    arg 2; ext
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  conv_lhs =>
    arg 2; ext
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

theorem sandwich_run (l r : List (Mat k A N)) (x : Mat k A N) :
    sandwich (run l) x (run r) = run (l ++ [x] ++ r) := by
  funext i j; exact (run_between l r x i j).symm

theorem splice_run (δ ε x : Mat k A N) (i j : Fin N) :
    splice δ ε x i j = ∑ r ∈ Finset.range N, ∑ s ∈ Finset.range N,
      run (List.replicate r δ ++ [x] ++ List.replicate s ε) i j := by
  refine (sandwich_sum δ x (layer ε) i j).trans ?_
  simp only [← run_replicate,sandwich_run]

theorem twice_run (δ ε η x y : Mat k A N) (i j : Fin N) :
    twice δ ε η x y i j = ∑ r ∈ Finset.range N, ∑ s ∈ Finset.range N, ∑ t ∈ Finset.range N,
      run (List.replicate r δ ++ [x] ++ List.replicate s ε ++ [y] ++
        List.replicate t η) i j := by
  rw [twice,show splice ε η y =
    fun v w => ∑ s ∈ Finset.range N, ∑ t ∈ Finset.range N,
      run (List.replicate s ε ++ [y] ++ List.replicate t η) v w from
    funext fun v => funext fun w => splice_run ε η y v w,sandwich_sum]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro s _
  simp only [← run_replicate,List.append_assoc,sandwich,Finset.mul_sum]
  conv_lhs =>
    arg 2; ext
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  exact (run_between (List.replicate r δ)
    (List.replicate s ε ++ ([y] ++ List.replicate t η)) x i j).symm.trans
      (by simp only [List.append_assoc])

theorem taylor_run (m : Ops k A) (m0 : m [] = 0) (l : List (Mat k A N)) (i j : Fin N) :
    taylor m (run l i j) = contract m l i j [] := by
  simpa only [word_nil,one_mul] using run_eval m m0 l i j []

theorem splice_taylor (m : Ops k A) (m0 : m [] = 0) (δ ε x : Mat k A N) (i j : Fin N) :
    taylor m (splice δ ε x i j) = diff m δ ε x i j := by
  simp only [splice_run,map_sum,taylor_run m m0,diff]

theorem twice_taylor (m : Ops k A) (m0 : m [] = 0) (δ ε η x y : Mat k A N) (i j : Fin N) :
    taylor m (twice δ ε η x y i j) = comp m δ ε η x y i j := by
  simp only [twice_run,map_sum,taylor_run m m0,comp]

#print axioms splice_taylor
#print axioms twice_taylor

end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
end
