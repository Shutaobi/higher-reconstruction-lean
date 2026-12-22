import HigherReconstruction.LLDecomp
/-! Cogenerator detection on the triangular matrix coalgebra. The bar
derivative and transported paths use different left and right maps; the
two endpoints, not an arbitrary reduced normalization, supply the terms
with the empty path. -/

noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped Classical TensorProduct
universe u v w z
variable {k : Type u} [Field k] {A : Type v} {B : Type w} {N : ℕ}
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 5400

structure Triangular (S : WMat k A N) : Prop where
  below : ∀ i j, j < i → S i j = 0
  diagonal : ∀ i, S i i = 1

theorem triangular (δ : Mat k A N) (h : Upper δ) : Triangular (paths δ) :=
  ⟨lower δ h, diag δ h⟩

def Variation (X Y D : WMat k A N) : Prop :=
  ∀ i j, deconcat (D i j) = (∑ v, D i v ⊗ₜ[k] X v j) + ∑ v, Y i v ⊗ₜ[k] D v j

theorem detected {X Y D : WMat k A N} (x : Triangular X) (y : Triangular Y)
    (h : Variation X Y D) (lo : ∀ i j, j < i → D i j = 0)
    (zero : ∀ i j, corestrict (D i j) = 0) (i j : Fin N) : D i j = 0 := by
  induction n : j.val - i.val using Nat.strong_induction_on generalizing i j with
  | h r ih =>
    by_cases lt : j < i
    · exact lo i j lt
    apply primitive_detected _ _ (zero i j)
    rw [h i j]
    congr 1
    · rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j),x.diagonal]
      intro t _ ne
      rcases lt_or_gt_of_ne ne with l | l
      · by_cases p : t < i
        · rw [lo i t p,TensorProduct.zero_tmul]
        · rw [ih (t.val-i.val) (by omega) i t rfl,TensorProduct.zero_tmul]
      · rw [x.below t j l,TensorProduct.tmul_zero]
    · rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i),y.diagonal]
      intro t _ ne
      rcases lt_or_gt_of_ne ne with l | l
      · rw [y.below i t l,TensorProduct.zero_tmul]
      · by_cases p : j < t
        · rw [lo t j p,TensorProduct.tmul_zero]
        · rw [ih (j.val-t.val) (by omega) t j rfl,TensorProduct.tmul_zero]

theorem same_paths {X Y : WMat k A N} (x : Triangular X) (y : Triangular Y)
    (hx : MatrixGroupLike X) (hy : MatrixGroupLike Y)
    (q : ∀ i j, corestrict (X i j) = corestrict (Y i j)) :
    ∀ i j, X i j = Y i j := by
  intro i j
  apply sub_eq_zero.mp
  refine detected (D:=fun i j => X i j - Y i j) x y ?_ ?_ ?_ i j
  · intro i j
    simp only [map_sub,hx i j,hy i j,TensorProduct.sub_tmul,TensorProduct.tmul_sub,
      Finset.sum_sub_distrib]
    abel
  · intro i j lt
    simp only [x.below _ _ lt,y.below _ _ lt,sub_self]
  · intro i j
    rw [map_sub,q i j,sub_self]

#print axioms same_paths

end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
end
