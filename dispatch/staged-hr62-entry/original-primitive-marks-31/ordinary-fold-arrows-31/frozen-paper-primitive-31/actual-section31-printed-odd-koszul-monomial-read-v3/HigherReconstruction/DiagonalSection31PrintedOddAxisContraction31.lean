import HigherReconstruction.DiagonalSection31OddAxisMonomial31
import HigherReconstruction.DiagonalNormalAnti

/-! The actual odd-axis operator on the original periodic exterior
diagonal. In monomial coordinates it sends λᵢtᵢ^j to tᵢ^(j+1)/(j+1)
and tᵢ^j to zero, with no postulated contraction or changed model. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Small
open HigherReconstruction.ContactFormal.HKR
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.FormalDiagonalHessian
open scoped TensorProduct
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]

def printedAxisLambda31 (i : I) : Exterior k I ⊗[k] Exterior k I :=
  (theta k i) ⊗ₜ[k] (1 : Exterior k I) - (1 : Exterior k I) ⊗ₜ[k] (theta k i)

theorem printedAxisLambda_coeff31 (i : I) :
    coeff (evenBar k I).sign (axis k (some i)) (1:k)
      ((1 : Exterior k I) ⊗ₜ[k] (1 : Exterior k I)) = printedAxisLambda31 (k:=k) i := by
  change coeff (evenBar k I).sign (theta k i) (1:k)
    ((1 : Exterior k I) ⊗ₜ[k] (1 : Exterior k I)) =
    (theta k i) ⊗ₜ[k] (1 : Exterior k I) - (1 : Exterior k I) ⊗ₜ[k] (theta k i)
  simp only [coeff_apply,map_one,one_mul,mul_one,one_smul]

omit [Fintype I] [CharZero k] [DecidableEq I] in
theorem printedAxisContraction_unitZero31 (i : I) :
    ((contraction k i).rTensor (Exterior k I))
      ((1 : Exterior k I) ⊗ₜ[k] (1 : Exterior k I)) = 0 := by
  have e := contraction_scalar (k:=k) i (1 : Periodic k)
  rw [map_one] at e
  rw [LinearMap.rTensor_tmul,e,TensorProduct.zero_tmul]

theorem printedAxisContraction_lambda31 (i : I) :
    ((contraction k i).rTensor (Exterior k I)) (printedAxisLambda31 (k:=k) i) =
      (1 : Exterior k I) ⊗ₜ[k] (1 : Exterior k I) := by
  have e := actual_anti (k:=k) i (some i) (1:k)
    ((1 : Exterior k I) ⊗ₜ[k] (1 : Exterior k I))
  rw [printedAxisContraction_unitZero31,map_zero,zero_add,printedAxisLambda_coeff31,if_pos rfl] at e
  exact e

theorem printedAxisContraction_raise_lambda31 {n : ℕ} (i : I) (m : Cell I n) :
    raise ((contraction k i).rTensor (Exterior k I)) i n
      (manuscriptAxisMonomial31 i m (printedAxisLambda31 (k:=k) i)) =
    (((m.count (some i)+1 : ℕ) : k)⁻¹) •
      manuscriptAxisMonomial31 i (m.add i) ((1 : Exterior k I) ⊗ₜ[k] (1 : Exterior k I)) := by
  rw [raise_manuscriptAxis31,printedAxisContraction_lambda31]

theorem printedAxisContraction_raise_unit31 {n : ℕ} (i : I) (m : Cell I n) :
    raise ((contraction k i).rTensor (Exterior k I)) i n
      (manuscriptAxisMonomial31 i m ((1 : Exterior k I) ⊗ₜ[k] (1 : Exterior k I))) = 0 := by
  calc
    _ = (((m.count (some i)+1 : ℕ) : k)⁻¹) •
        manuscriptAxisMonomial31 i (m.add i) (0 : Exterior k I ⊗[k] Exterior k I) := by
      rw [raise_manuscriptAxis31,printedAxisContraction_unitZero31]
    _ = 0 := by
      simp only [manuscriptAxisMonomial31,unitAt,Finsupp.lsingle_apply,
        Finsupp.single_zero,smul_zero]

#print axioms printedAxisLambda_coeff31
#print axioms printedAxisContraction_lambda31
#print axioms printedAxisContraction_raise_lambda31
#print axioms printedAxisContraction_raise_unit31
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Small
end
