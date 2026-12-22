import HigherReconstruction.DiagonalSection31DROriginalOmegaOneCutMixedAssemble31
import HigherReconstruction.DiagonalSection31DROriginalOmegaOneCutHorizontal31

/-! The native mixed curvature at one frozen cut is the image of the
original polynomial evolution residual. Its zero follows from the old
Equations; no full inverse or model comparison is used. -/
noncomputable section
namespace HigherReconstruction.HRForms.Line
open HigherReconstruction.OddRoof.CompletedInterval
open scoped TensorProduct
variable {k V U W : Type} [Field k] [CharZero k]
  [AddCommGroup V] [Module k V] [AddCommGroup U] [Module k U]
  [AddCommGroup W] [Module k W]

theorem cut_evolution_residual31 (d₀ : U →ₗ[k] V)
    (R : V →ₗ[k] U →ₗ[k] V) (L : U →ₗ[k] V →ₗ[k] V)
    (h : ∀ v u, L u v = R v u) (x : V ⊗[k] Polynomial k) (y : U ⊗[k] Polynomial k) :
    let x₀ := (polyPiece31 k).lTensor V x
    let y₁ := -(dpolyPiece31 k).lTensor U y
    d₀.rTensor (Forms k 1) ((piece k 1 1).subtype.lTensor U y₁) +
      (d k 1).lTensor V ((poly31 k).toLinearMap.lTensor V x) +
      (2:k)⁻¹ • (binary 1 (-1) 0 1 R x₀ y₁ + binary 1 0 1 0 L y₁ x₀) =
    (dpoly31 k).lTensor V
      (Polynomial.derivative.lTensor V x - (d₀.rTensor (Polynomial k) y + bracket R x y)) := by
  dsimp only
  rw [cut_horizontal_negative_dt31, vertical_even_tensor31, cut_mixed_negative_dt31 R L h]
  simp only [map_add, map_neg, map_sub, sub_eq_add_neg]
  abel

theorem cut_evolution_of_equations31 (d₀ : U →ₗ[k] V) (d₁ : V →ₗ[k] W)
    (R : V →ₗ[k] U →ₗ[k] V) (L : U →ₗ[k] V →ₗ[k] V) (B : V →ₗ[k] V →ₗ[k] W)
    (h : ∀ v u, L u v = R v u) {u v : V} {x : V ⊗[k] Polynomial k} {y : U ⊗[k] Polynomial k}
    (e : Equations d₀ d₁ R B u v x y) :
    let x₀ := (polyPiece31 k).lTensor V x
    let y₁ := -(dpolyPiece31 k).lTensor U y
    d₀.rTensor (Forms k 1) ((piece k 1 1).subtype.lTensor U y₁) +
      (d k 1).lTensor V ((poly31 k).toLinearMap.lTensor V x) +
      (2:k)⁻¹ • (binary 1 (-1) 0 1 R x₀ y₁ + binary 1 0 1 0 L y₁ x₀) = 0 := by
  dsimp only
  rw [cut_evolution_residual31 d₀ R L h, e.evolution, sub_self, map_zero]

#print axioms cut_evolution_residual31
#print axioms cut_evolution_of_equations31
end HigherReconstruction.HRForms.Line
end
