import Mathlib.RingTheory.Flat.Basic

/-! The two sides of the original scalar tensor commute as linear maps,
rather than identifying two factors by changing the presentation. -/
noncomputable section
open scoped TensorProduct
namespace HigherReconstruction.D5ActualWallFlatCech
universe u
variable {R A B P Q : Type u} [CommRing R]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]

theorem actualTensor_ladder (f : A →ₗ[R] B) (q : P →ₗ[R] Q) (z : A ⊗[R] P) :
    (f.rTensor Q) ((q.lTensor A) z) = (q.lTensor B) ((f.rTensor P) z) := by
  have h : (f.rTensor Q).comp (q.lTensor A) = (q.lTensor B).comp (f.rTensor P) := by
    apply TensorProduct.ext'
    intro a x
    simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
  exact DFunLike.congr_fun h z

#print axioms actualTensor_ladder
end HigherReconstruction.D5ActualWallFlatCech
end
