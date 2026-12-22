import Mathlib.RingTheory.TensorProduct.Basic

/-! If the actual first affine target is the scalar tensor of the old
one, a homomorphism out of the old central scalars extends to the new
target through that exact tensor target equivalence. Actuality can be
tested on the old generators, because the left factor is fixed. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open scoped TensorProduct
universe u
variable {B A R D E E' : Type u}
variable [CommRing B] [CommRing A] [CommRing R] [CommRing D] [Ring E] [Ring E']
variable [Algebra B A] [Algebra B R] [Algebra B E] [Algebra A D] [Algebra A E']
variable (target : (A ⊗[B] R) ≃ₐ[A] D) (old : R →ₐ[B] E)

def nativeActualRelativeTensorCenter : D →ₐ[A] (A ⊗[B] E) :=
  (Algebra.TensorProduct.map (AlgHom.id A A) old).comp target.symm.toAlgHom

theorem nativeActualRelativeTensorCenter_reads
    (F : (A ⊗[B] E) ≃ₐ[A] E') (actual : D →ₐ[A] E')
    (oldReads : ∀ r : R, F ((1 : A) ⊗ₜ[B] old r) = actual (target ((1 : A) ⊗ₜ[B] r)))
    (d : D) :
    F (nativeActualRelativeTensorCenter target old d) = actual d := by
  let base := Algebra.TensorProduct.map (AlgHom.id A A) old
  have gen (r : R) : F (base ((1 : A) ⊗ₜ[B] r)) = actual (target ((1 : A) ⊗ₜ[B] r)) :=
    oldReads r
  have all (w : A ⊗[B] R) : F (base w) = actual (target w) := by
    induction w using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul b r =>
      have hb : b • ((1 : A) ⊗ₜ[B] r) = b ⊗ₜ[B] r := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [← hb]
      simp only [map_smul, gen]
  change F (base (target.symm d)) = actual d
  rw [all, target.apply_symm_apply]

theorem nativeActualRelativeTensorCenter_reads_disk (a : A) :
    nativeActualRelativeTensorCenter target old (algebraMap A D a) = algebraMap A (A ⊗[B] E) a :=
  (nativeActualRelativeTensorCenter target old).commutes a

#print axioms nativeActualRelativeTensorCenter
#print axioms nativeActualRelativeTensorCenter_reads
#print axioms nativeActualRelativeTensorCenter_reads_disk
end HigherReconstruction.D5ActualAffine
end
