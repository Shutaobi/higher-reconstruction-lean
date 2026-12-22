import HigherReconstruction.DiagonalSection31DROriginalOmegaOneCutOneForm31

/-! On one old interval cut, the actual shifted binary in bidegree (0,1)
is polynomial convolution placed before dt₀. The remaining shift sign is
the original scalar attached to the input coefficient bracket. -/
noncomputable section
namespace HigherReconstruction.HRForms.Line
open HigherReconstruction.OddRoof.CompletedInterval
open HigherReconstruction.OddRoof.DiscChart.Weight (χ)
open scoped TensorProduct
variable {k V U W : Type} [Field k]
  [AddCommGroup V] [Module k V] [AddCommGroup U] [Module k U]
  [AddCommGroup W] [Module k W]

theorem cut_mixed_right31 (F : V →ₗ[k] U →ₗ[k] W)
    (x : V ⊗[k] Polynomial k) (y : U ⊗[k] Polynomial k) :
    binary 1 (-1) 0 1 F ((polyPiece31 k).lTensor V x) ((dpolyPiece31 k).lTensor U y) =
      (dpoly31 k).lTensor W (bracket F x y) := by
  induction x with
  | zero => simp
  | add _ _ ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | tmul v p =>
    induction y with
    | zero => simp
    | add _ _ ha hb => simp only [map_add, ha, hb]
    | tmul u q =>
      rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, binary_pure,
        bracket_pure, LinearMap.lTensor_tmul]
      simp only [zero_mul, show χ k 0 = 1 by simp [χ], one_smul]
      change F v u ⊗ₜ[k] (poly31 k p * (poly31 k q * dtime31 k)) =
        F v u ⊗ₜ[k] (poly31 k (p*q) * dtime31 k)
      rw [map_mul, mul_assoc]

#print axioms cut_mixed_right31
end HigherReconstruction.HRForms.Line
end
