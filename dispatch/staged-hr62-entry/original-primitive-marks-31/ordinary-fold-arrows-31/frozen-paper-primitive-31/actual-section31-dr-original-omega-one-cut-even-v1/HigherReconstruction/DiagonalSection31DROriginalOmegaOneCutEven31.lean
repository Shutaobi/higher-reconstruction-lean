import HigherReconstruction.DiagonalSection31DROriginalOmegaOneCutOneForm31

/-! The even curvature at an actual Ω₁ cut is the old coefficient
curvature (the same polynomial bracket and half-term), inserted in the
even forms. This is independent of the mixed evolution computation. -/
noncomputable section
namespace HigherReconstruction.HRForms.Line
open HigherReconstruction.OddRoof.CompletedInterval
open HigherReconstruction.OddRoof.DiscChart.Weight (χ)
open scoped TensorProduct
variable {k V W : Type} [Field k]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

theorem cut_even_binary31 (B : V →ₗ[k] V →ₗ[k] W)
    (a b : V ⊗[k] Polynomial k) :
    binary 1 0 0 0 B ((polyPiece31 k).lTensor V a) ((polyPiece31 k).lTensor V b) =
      (poly31 k).toLinearMap.lTensor W (bracket B a b) := by
  induction a with
  | zero => simp
  | add _ _ ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | tmul v p =>
    induction b with
    | zero => simp
    | add _ _ ha hb => simp only [map_add, ha, hb]
    | tmul w q =>
      rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, binary_pure,
        bracket_pure, LinearMap.lTensor_tmul]
      simp only [mul_zero, show χ k 0 = 1 by simp [χ], one_smul]
      change B v w ⊗ₜ[k] (poly31 k p * poly31 k q) =
        B v w ⊗ₜ[k] (poly31 k (p*q))
      rw [map_mul]

theorem cut_even_horizontal31 (d₁ : V →ₗ[k] W) (x : V ⊗[k] Polynomial k) :
    d₁.rTensor (Forms k 1) ((poly31 k).toLinearMap.lTensor V x) =
      (poly31 k).toLinearMap.lTensor W (d₁.rTensor (Polynomial k) x) := by
  induction x with
  | zero => simp only [map_zero]
  | add _ _ ha hb => simp only [map_add, ha, hb]
  | tmul v p => simp only [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul]

theorem cut_even_curvature31 (d₁ : V →ₗ[k] W) (B : V →ₗ[k] V →ₗ[k] W)
    (x : V ⊗[k] Polynomial k) :
    d₁.rTensor (Forms k 1) ((poly31 k).toLinearMap.lTensor V x) +
      (2:k)⁻¹ • binary 1 0 0 0 B ((polyPiece31 k).lTensor V x) ((polyPiece31 k).lTensor V x) =
    (poly31 k).toLinearMap.lTensor W
      (d₁.rTensor (Polynomial k) x + (2:k)⁻¹ • bracket B x x) := by
  rw [cut_even_horizontal31, cut_even_binary31, map_add, map_smul]

#print axioms cut_even_binary31
#print axioms cut_even_horizontal31
#print axioms cut_even_curvature31
end HigherReconstruction.HRForms.Line
end
