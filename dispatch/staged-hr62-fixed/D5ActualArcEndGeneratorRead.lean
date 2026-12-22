import Mathlib.RingTheory.TensorProduct.Basic

/-! The images of the original generators on the true arc are
compatible with both the disk and the original wire scalars.
There is no flatness or finiteness of the Cartan tensor in this step. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open scoped TensorProduct
universe u
variable {B O W D Γ E : Type u} [CommRing B] [CommRing O] [CommRing W] [CommRing D]
    [Ring Γ] [Ring E] [Algebra B O] [Algebra B Γ] [Algebra W Γ] [Algebra O E] [Algebra D E]
variable (F : O ⊗[B] Γ ≃ₐ[O] E)

theorem nativeActualEndTensor_one_tmul_wire_smul (f : W →+* D)
    (wire : ∀ w, F ((1 : O) ⊗ₜ[B] algebraMap W Γ w) = algebraMap D E (f w))
    (w : W) (x : Γ) :
    F ((1 : O) ⊗ₜ[B] (w • x)) = f w • F ((1 : O) ⊗ₜ[B] x) := by
  calc
    _ = F (((1 : O) ⊗ₜ[B] algebraMap W Γ w) * ((1 : O) ⊗ₜ[B] x)) := by
      simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, Algebra.smul_def]
    _ = _ := by rw [map_mul, wire, Algebra.smul_def]

theorem nativeActualEndTensor_tmul_disk_smul (d : O →+* D)
    (disk : ∀ a, algebraMap O E a = algebraMap D E (d a)) (a : O) (x : Γ) :
    F (a ⊗ₜ[B] x) = d a • F ((1 : O) ⊗ₜ[B] x) := by
  calc
    _ = F (algebraMap O (O ⊗[B] Γ) a * ((1 : O) ⊗ₜ[B] x)) := by
      change _ = F ((a ⊗ₜ[B] (1 : Γ)) * ((1 : O) ⊗ₜ[B] x))
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    _ = _ := by rw [map_mul, F.commutes, disk, Algebra.smul_def]

#print axioms nativeActualEndTensor_one_tmul_wire_smul
#print axioms nativeActualEndTensor_tmul_disk_smul
end HigherReconstruction.D5ActualAffine
end
