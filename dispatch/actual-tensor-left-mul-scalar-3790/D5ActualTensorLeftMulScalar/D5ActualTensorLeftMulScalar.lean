import HROriginalKMOriginalArcChartCompletedRings

/-! Left multiplication by the literal left tensor scalar is the
canonical left module action, without re-solving a large algebra tower. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open scoped TensorProduct
universe u
theorem actualTensor_tmul_one_mul_eq_leftScalar
    {D R A : Type u} [CommRing D] [CommRing R] [CommRing A] [Algebra D R] [Algebra D A]
    (r : R) (z : R ⊗[D] A) :
    (r ⊗ₜ[D] (1 : A)) * z = r • z := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [mul_zero, smul_zero]
  | add a b ha hb => simp only [mul_add, smul_add, ha, hb]
  | tmul a b =>
    calc
      _ = (r * a) ⊗ₜ[D] b := by rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      _ = _ := (TensorProduct.smul_tmul' r a b).symm

#print axioms actualTensor_tmul_one_mul_eq_leftScalar
end HigherReconstruction.D5ActualAffine
end
