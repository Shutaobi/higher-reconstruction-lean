import HigherReconstruction.LLWords
/-! Deconcatenation of a finite set of triangular paths cuts a path
at exactly one vertex. -/

noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped Classical TensorProduct
universe u v w z
variable {k : Type u} [Field k] {A : Type v} {B : Type w} {N : ℕ}
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 5400

variable (δ : Mat k A N)
def MatrixGroupLike (S : WMat k A N) : Prop :=
  ∀ i j, deconcat (S i j) = ∑ v, S i v ⊗ₜ[k] S v j

theorem matrix_split (h : Upper δ) : MatrixGroupLike (paths δ) := by
  intro i j
  induction r : N - i.val using Nat.strong_induction_on generalizing i with
  | h n ih =>
    have hh (v : Fin N) :
        deconcat (letter (δ i v) * paths δ v j) =
          (1 : Words k A) ⊗ₜ[k] (letter (δ i v) * paths δ v j) +
          ∑ t, (letter (δ i v) * paths δ v t) ⊗ₜ[k] paths δ t j := by
      by_cases hv : v ≤ i
      · simp [h i v hv]
      rw [deconcat_letter_mul,ih (N-v.val) (by omega) v rfl,map_sum]
      simp only [TensorProduct.map_tmul,LinearMap.mul_apply',LinearMap.id_apply]
    have row (t : Fin N) : paths δ i t ⊗ₜ[k] paths δ t j =
        (if i=t then (1 : Words k A) ⊗ₜ[k] paths δ i j else 0) +
        ∑ v, (letter (δ i v) * paths δ v t) ⊗ₜ[k] paths δ t j := by
      rw [step δ h i t,TensorProduct.add_tmul,TensorProduct.sum_tmul]
      by_cases e : i=t <;> simp [e]
    simp only [row,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true]
    rw [Finset.sum_comm]
    rw [step δ h i j,map_add,map_sum,TensorProduct.tmul_add,TensorProduct.tmul_sum]
    simp only [hh,Finset.sum_add_distrib]
    rw [add_assoc]
    congr 1
    by_cases e : i=j <;> simp [e,deconcat_one]

theorem transformed (h : Upper δ) (F : List A → Letters k B) :
    MatrixGroupLike (fun i j => expand F (paths δ i j)) := by
  intro i j
  change (deconcat.comp (expand F)) (paths δ i j) = _
  rw [expand_is_coalgebra,LinearMap.comp_apply,matrix_split δ h i j,map_sum]
  simp only [TensorProduct.map_tmul]

#print axioms matrix_split

end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
end
