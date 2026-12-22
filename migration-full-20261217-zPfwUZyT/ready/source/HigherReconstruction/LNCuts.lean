import HigherReconstruction.LNDetect
/-! A single marked arrow and two composable marked arrows in the
actual ordered matrix coalgebra. No triangularity assumption is placed
on either marked matrix. -/

noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped Classical TensorProduct
universe u v w z
variable {k : Type u} [Field k] {A : Type v} {B : Type w} {N : ℕ}
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 5400

def sandwich (X : WMat k A N) (x : Mat k A N) (Y : WMat k A N) : WMat k A N :=
  fun i j => ∑ a, ∑ b, X i a * letter (x a b) * Y b j

def splice (δ ε x : Mat k A N) : WMat k A N := sandwich (paths δ) x (paths ε)

def twice (δ ε η x y : Mat k A N) : WMat k A N :=
  sandwich (paths δ) x (splice ε η y)

theorem sum_swap₂ {V : Type*} [AddCommMonoid V] (f : Fin N → Fin N → Fin N → V) :
    (∑ a, ∑ b, ∑ i, f a b i) = ∑ i, ∑ a, ∑ b, f a b i := by
  conv_lhs =>
    arg 2; ext
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

variable {δ ε η : Mat k A N}

theorem splice_split (d : Upper δ) (e : Upper ε) (x : Mat k A N) :
    Variation (paths ε) (paths δ) (splice δ ε x) := by
  intro i j
  simp only [splice,sandwich,map_sum,deconcat_marked,matrix_split δ d _ _,matrix_split ε e _ _,
    cutR,cutL,TensorProduct.map_tmul,LinearMap.id_apply,leftMul_apply,rightMul_apply,
    TensorProduct.sum_tmul,TensorProduct.tmul_sum,Finset.sum_add_distrib]
  simp only [mul_assoc]
  rw [add_comm]
  congr 1 <;> exact sum_swap₂ _

theorem twice_split (d : Upper δ) (e : Upper ε) (z : Upper η) (x y : Mat k A N)
    (i j : Fin N) :
    deconcat (twice δ ε η x y i j) =
      (∑ v, twice δ ε η x y i v ⊗ₜ[k] paths η v j) +
      (∑ v, splice δ ε x i v ⊗ₜ[k] splice ε η y v j) +
      ∑ v, paths δ i v ⊗ₜ[k] twice δ ε η x y v j := by
  have cut (a b : Fin N) :
      deconcat (paths δ i a * letter (x a b) * splice ε η y b j) =
        (∑ v, paths δ i v ⊗ₜ[k] (paths δ v a * letter (x a b) * splice ε η y b j)) +
        (∑ v, (paths δ i a * letter (x a b) * splice ε η y b v) ⊗ₜ[k] paths η v j) +
        ∑ v, (paths δ i a * letter (x a b) * paths ε b v) ⊗ₜ[k] splice ε η y v j := by
    rw [deconcat_marked,matrix_split δ d i a,splice_split e z y b j]
    simp only [map_add,map_sum,
      cutR,cutL,TensorProduct.map_tmul,LinearMap.id_apply,leftMul_apply,rightMul_apply,
      mul_assoc,add_assoc]
  unfold twice
  rw [show splice δ ε x = sandwich (paths δ) x (paths ε) from rfl]
  simp only [sandwich,map_sum,cut,TensorProduct.sum_tmul,TensorProduct.tmul_sum,
    Finset.sum_add_distrib]
  rw [add_assoc,add_comm]
  congr 1
  · congr 1 <;> exact sum_swap₂ _
  · exact sum_swap₂ _

#print axioms splice_split
#print axioms twice_split

end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
end
