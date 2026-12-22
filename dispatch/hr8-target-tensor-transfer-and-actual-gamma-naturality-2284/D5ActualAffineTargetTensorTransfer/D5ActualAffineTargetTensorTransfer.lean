import Mathlib.RingTheory.TensorProduct.Basic

/-! Transfer an actual affine target map through the two specified
tensor base changes. The canonical lift is determined by its right
generators because both competing maps are linear over the left factor. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open scoped TensorProduct
universe u
variable {B A R R' S S' : Type u}
variable [CommRing B] [CommRing A] [CommRing R] [CommRing R'] [CommRing S] [CommRing S']
variable [Algebra B A] [Algebra B R] [Algebra B S] [Algebra A R'] [Algebra A S']
variable (target : (A ⊗[B] R) ≃ₐ[A] R') (sections : (A ⊗[B] S) ≃ₐ[A] S') (old : R ≃ₐ[B] S)

def nativeActualAffineTargetTensorTransfer : R' ≃ₐ[A] S' :=
  (target.symm.trans (Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[A] A) old)).trans sections

theorem nativeActualAffineTargetTensorTransfer_reads
    (actual : R' →ₐ[A] S')
    (square : ∀ r : R, actual (target ((1 : A) ⊗ₜ[B] r)) = sections ((1 : A) ⊗ₜ[B] old r))
    (r' : R') :
    actual r' = nativeActualAffineTargetTensorTransfer target sections old r' := by
  let base := Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[A] A) old
  have gen (r : R) : actual (target ((1 : A) ⊗ₜ[B] r)) = sections (base ((1 : A) ⊗ₜ[B] r)) := by
    change actual (target ((1 : A) ⊗ₜ[B] r)) = sections ((1 : A) ⊗ₜ[B] old r)
    exact square r
  have all (w : A ⊗[B] R) : actual (target w) = sections (base w) := by
    induction w using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul b r =>
      have hb : b • ((1 : A) ⊗ₜ[B] r) = b ⊗ₜ[B] r := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [← hb]
      simp only [map_smul, gen]
  change actual r' = sections (base (target.symm r'))
  rw [← all (target.symm r'), target.apply_symm_apply]

#print axioms nativeActualAffineTargetTensorTransfer
#print axioms nativeActualAffineTargetTensorTransfer_reads
end HigherReconstruction.D5ActualAffine
end
