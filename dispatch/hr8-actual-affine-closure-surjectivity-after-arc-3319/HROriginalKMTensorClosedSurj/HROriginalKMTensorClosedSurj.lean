import HROriginalKMTensorUniversalTools

/-! Surjectivity survives these scheme base changes without
flatness. The image contains every pure tensor from the two
literal generator readings, and hence every sum. -/
open scoped TensorProduct
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTensorClosedSurj
open HROriginalKMTensorUniversalTools
universe u
variable (R S E F : Type u) [CommRing R] [CommRing S] [CommRing E] [CommRing F]
variable [Algebra R S] [Algebra R E] [Algebra R F]

private theorem tensor_chart_pure (D : Type u) [CommRing D] [Algebra R D] (s : S) (d : D) :
    tensorLeftRing R S D s * tensorRightRing R S D d = s ⊗ₜ[R] d := by
  change (s ⊗ₜ[R] (1 : D)) * ((1 : S) ⊗ₜ[R] d) = s ⊗ₜ[R] d
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

theorem tensor_chart_surj_of_generator_reads
    (f : S ⊗[R] E →+* S ⊗[R] F) (a : E →+* F) (h : Function.Surjective a)
    (h₀ : ∀ y, f (tensorLeftRing R S E y) = tensorLeftRing R S F y)
    (h₁ : ∀ z, f (tensorRightRing R S E z) = tensorRightRing R S F (a z)) :
    Function.Surjective f := by
  intro t
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | tmul y z =>
    obtain ⟨x, hx⟩ := h z
    refine ⟨y ⊗ₜ[R] x, ?_⟩
    calc
      _ = f (tensorLeftRing R S E y * tensorRightRing R S E x) := by rw [tensor_chart_pure R S E]
      _ = tensorLeftRing R S F y * tensorRightRing R S F z := by rw [map_mul, h₀, h₁, hx]
      _ = _ := tensor_chart_pure R S F y z
  | add x y hx hy =>
    obtain ⟨x', hx'⟩ := hx
    obtain ⟨y', hy'⟩ := hy
    exact ⟨x' + y', by rw [map_add, hx', hy']⟩

#print axioms tensor_chart_surj_of_generator_reads
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTensorClosedSurj
