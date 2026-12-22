import HigherReconstruction.DiagonalNormalInsert
/-! Graded normalized bar resolution of the ordinary diagonal.
All outer tensors are unrotated; k-linear maps are not required to be continuous. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open scoped TensorProduct
open Finset HigherReconstruction.ContactFormal.OddLaurent
    HigherReconstruction.ContactFormal.BarAdjacent
variable {k A : Type} [Field k] [Ring A] [Algebra k A] {n : ℕ}
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 125000

/-- Multiplication of the two outside coefficients, at length zero. -/
def epsilon : Outer k A 0 →ₗ[k] A :=
  (LinearMap.mul' k A).comp (LinearMap.lTensor A
    ((TensorProduct.lid k A).toLinearMap.comp
      ((PiTensorProduct.isEmptyEquiv (Fin 0)).toLinearMap.rTensor A)))

theorem epsilon_term (a b : A) (w : Fin 0 → A) :
    epsilon (term (k:=k) a w b) = a*b := by
  simp only [epsilon,term,outer,letterTensor,LinearMap.comp_apply,LinearMap.lTensor_tmul,
    LinearMap.rTensor_tmul,LinearEquiv.coe_coe,PiTensorProduct.isEmptyEquiv_apply_tprod,
    TensorProduct.lid_tmul,one_smul]
  rfl

theorem hasSection : ∃ r : Aug k A →ₗ[k] A, norm.comp r = LinearMap.id :=
  LinearMap.exists_rightInverse_of_surjective _ (LinearMap.range_eq_top.mpr
    (scalars k A).mkQ_surjective)

def representative : Aug k A →ₗ[k] A := Classical.choose hasSection

theorem diff_scalar (a : A) :
    ∃ c : k, representative (k:=k) (norm a) - a = c • (1 : A) := by
  have e : norm (k:=k) (representative (k:=k) (norm a) - a) = 0 := by
    rw [map_sub,sub_eq_zero]
    exact LinearMap.congr_fun (Classical.choose_spec hasSection) (norm a)
  exact (Submodule.mem_span_singleton.mp ((Submodule.Quotient.mk_eq_zero _).mp e)).imp
    fun _ h => h.symm

def fold (n : ℕ) : Outer k A (n+1) →ₗ[k] A ⊗[k] Outer k A n :=
  LinearMap.lTensor A ((representative.rTensor _).comp
    ((TensorProduct.assoc k (Aug k A) (Word k A n) A).toLinearMap.comp
      ((separate k A n).toLinearMap.rTensor A)))

theorem fold_term (a b : A) (w : Fin (n+1) → A) :
    fold (k:=k) n (term a w b) = a ⊗ₜ[k] term (representative (k:=k) (norm (w 0))) (rest w) b := by
  simp only [fold,term,outer,LinearMap.comp_apply,LinearMap.lTensor_tmul,
    LinearMap.rTensor_tmul,LinearEquiv.coe_coe,separate_apply,TensorProduct.assoc_tmul]

#print axioms epsilon_term
#print axioms diff_scalar
#print axioms fold_term
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
