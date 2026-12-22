import HigherReconstruction.DiagonalSection31DROriginalOmegaOneCutEvolution31
import HigherReconstruction.DiagonalSection31DROriginalOmegaOneDualTensorDetect31

/-! The original mixed curvature vanishes precisely when the old
polynomial evolution equation holds, at the same coefficient cut. No
converse on arbitrary completed forms is asserted here. -/
noncomputable section
namespace HigherReconstruction.HRForms.Line
open HigherReconstruction.OddRoof.CompletedInterval
open scoped TensorProduct
variable {k V U : Type} [Field k] [CharZero k]
  [AddCommGroup V] [Module k V] [AddCommGroup U] [Module k U]

theorem cut_evolution_iff31 (d₀ : U →ₗ[k] V)
    (R : V →ₗ[k] U →ₗ[k] V) (L : U →ₗ[k] V →ₗ[k] V)
    (h : ∀ v u, L u v = R v u) (x : V ⊗[k] Polynomial k) (y : U ⊗[k] Polynomial k) :
    let x₀ := (polyPiece31 k).lTensor V x
    let y₁ := -(dpolyPiece31 k).lTensor U y
    (d₀.rTensor (Forms k 1) ((piece k 1 1).subtype.lTensor U y₁) +
      (d k 1).lTensor V ((poly31 k).toLinearMap.lTensor V x) +
      (2:k)⁻¹ • (binary 1 (-1) 0 1 R x₀ y₁ + binary 1 0 1 0 L y₁ x₀) = 0) ↔
    Polynomial.derivative.lTensor V x = d₀.rTensor (Polynomial k) y + bracket R x y := by
  dsimp only
  rw [cut_evolution_residual31 d₀ R L h]
  constructor
  · intro e
    apply sub_eq_zero.mp
    apply dpoly_tensor_injective31 k V
    rw [map_zero]
    exact e
  · intro e
    rw [e, sub_self, map_zero]

#print axioms cut_evolution_iff31
end HigherReconstruction.HRForms.Line
end
