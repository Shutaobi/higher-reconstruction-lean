import HigherReconstruction.LLTyped
/-! Marked paths may cross any matrix entry, not necessarily an
upper-triangular one. Only the two exterior coalgebra factors are
triangular. Their two-ended filtration still detects a discrepancy on
cogenerators. -/

noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped Classical TensorProduct
universe u v w z
variable {k : Type u} [Field k] {A : Type v} {B : Type w} {N : ℕ}
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 5400

/-- The left end moves forward; the right end moves backwards.
Each proper cut reduces their combined remaining distance. -/
theorem unrestricted {X Y D : WMat k A N} (x : Triangular X) (y : Triangular Y)
    (h : Variation X Y D)
    (zero : ∀ i j, corestrict (D i j) = 0) (i j : Fin N) : D i j = 0 := by
  induction n : N - i.val + j.val using Nat.strong_induction_on generalizing i j with
  | h r ih =>
    apply primitive_detected _ _ (zero i j)
    rw [h i j]
    congr 1
    · rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j),x.diagonal]
      intro t _ ne
      rcases lt_or_gt_of_ne ne with l | l
      · rw [ih (N-i.val+t.val) (by omega) i t rfl,TensorProduct.zero_tmul]
      · rw [x.below t j l,TensorProduct.tmul_zero]
    · rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i),y.diagonal]
      intro t _ ne
      rcases lt_or_gt_of_ne ne with l | l
      · rw [y.below i t l,TensorProduct.zero_tmul]
      · rw [ih (N-t.val+j.val) (by omega) t j rfl,TensorProduct.tmul_zero]

theorem same_variation {X Y D E : WMat k A N} (x : Triangular X) (y : Triangular Y)
    (h : Variation X Y D) (e : Variation X Y E)
    (q : ∀ i j, corestrict (D i j) = corestrict (E i j)) (i j : Fin N) :
    D i j = E i j := by
  apply sub_eq_zero.mp
  refine unrestricted (D:=fun i j => D i j - E i j) x y ?_ ?_ i j
  · intro i j
    simp only [map_sub,h i j,e i j,TensorProduct.sub_tmul,TensorProduct.tmul_sub,
      Finset.sum_sub_distrib]
    abel
  · intro i j
    rw [map_sub,q i j,sub_self]

#print axioms same_variation

end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
end
