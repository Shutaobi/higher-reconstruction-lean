import D5ActualRelativeTensorCenter

/-! Read the marked central extension on a genuine old scalar, at
the same disk tensor generator used to define the target comparison. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open scoped TensorProduct
universe u
variable {B A R D E : Type u} [CommRing B] [CommRing A] [CommRing R] [CommRing D] [Ring E]
variable [Algebra B A] [Algebra B R] [Algebra B E] [Algebra A D]

theorem nativeActualRelativeTensorCenter_reads_old
    (target : (A ⊗[B] R) ≃ₐ[A] D) (old : R →ₐ[B] E) (r : R) :
    nativeActualRelativeTensorCenter target old (target ((1 : A) ⊗ₜ[B] r)) = (1 : A) ⊗ₜ[B] old r := by
  change Algebra.TensorProduct.map (AlgHom.id A A) old (target.symm (target ((1 : A) ⊗ₜ[B] r))) = _
  simp only [target.symm_apply_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]

#print axioms nativeActualRelativeTensorCenter_reads_old
end HigherReconstruction.D5ActualAffine
end
