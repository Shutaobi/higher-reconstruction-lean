import HigherReconstruction.LNCuts
/-! The cogenerator reads the unique empty-tail/empty-head term.
With two marked slots every term has length at least two. -/

noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped Classical TensorProduct
universe u v w z
variable {k : Type u} [Field k] {A : Type v} {B : Type w} {N : ℕ}
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 5400

variable {δ ε η : Mat k A N}

theorem sandwich_large (X Y : WMat k A N) (x : Mat k A N) (i j : Fin N) :
    sandwich X x Y i j ∈ AtLeast k A 1 := by
  refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => ?_
  exact atLeast_mul (atLeast_mul (atLeast_zero (X i a)) (atLeast_letter (x a b)))
    (atLeast_zero (Y b j))

theorem twice_read (x y : Mat k A N) (i j : Fin N) :
    corestrict (twice δ ε η x y i j) = 0 := by
  apply corestrict_atLeast_two
  unfold twice sandwich
  refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => ?_
  exact atLeast_mul (atLeast_mul (atLeast_zero (paths δ i a)) (atLeast_letter (x a b)))
    (sandwich_large (paths ε) (paths η) y b j)

theorem off_large (d : Upper δ) (i a : Fin N) (hi : a ≠ i) :
    paths δ i a ∈ AtLeast k A 1 := by
  rw [step δ d,if_neg (Ne.symm hi),zero_add]
  refine Submodule.sum_mem _ fun b _ => ?_
  exact atLeast_mul (atLeast_letter (δ i b)) (atLeast_zero (paths δ b a))

theorem splice_read (d : Upper δ) (e : Upper ε) (x : Mat k A N) (i j : Fin N) :
    corestrict (splice δ ε x i j) = x i j := by
  simp only [splice,sandwich,map_sum]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · rw [diag δ d,diag ε e,one_mul,mul_one,cogenerator]
    · intro b _ hb
      rw [diag δ d,one_mul]
      exact corestrict_atLeast_two (atLeast_mul (atLeast_letter (x i b))
        (off_large e b j (Ne.symm hb)))
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    exact corestrict_atLeast_two
      (atLeast_mul (atLeast_mul (off_large d i a ha) (atLeast_letter (x a b)))
        (atLeast_zero (paths ε b j)))

#print axioms splice_read
#print axioms twice_read

end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
end
