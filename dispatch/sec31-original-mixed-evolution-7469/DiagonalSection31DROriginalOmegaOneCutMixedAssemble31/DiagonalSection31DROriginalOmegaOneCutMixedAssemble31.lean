import HigherReconstruction.DiagonalSection31DROriginalOmegaOneCutMixedLeft31
import HigherReconstruction.DiagonalSection31DROriginalOmegaOneCutMixedRight31

/-! One actual cut of the mixed quadratic term, with both placements of
the negative dt component. The input coefficient identity is stated with
the exact old bidegrees and supplied separately on the original windows. -/
noncomputable section
namespace HigherReconstruction.HRForms.Line
open HigherReconstruction.OddRoof.CompletedInterval
open scoped TensorProduct
variable {k V U : Type} [Field k] [CharZero k]
  [AddCommGroup V] [Module k V] [AddCommGroup U] [Module k U]

private theorem halfDouble31 (a : V ⊗[k] Forms k 1) :
    (2:k)⁻¹ • (a + a) = a := by
  rw [← two_smul k a, inv_smul_smul₀ (by norm_num : (2:k) ≠ 0)]

omit [CharZero k] in
theorem cut_old_bracket_flip31 (R : V →ₗ[k] U →ₗ[k] V)
    (L : U →ₗ[k] V →ₗ[k] V) (h : ∀ v u, L u v = R v u)
    (x : V ⊗[k] Polynomial k) (y : U ⊗[k] Polynomial k) :
    bracket L y x = bracket R x y := by
  induction x with
  | zero => simp
  | add _ _ ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | tmul v p =>
    induction y with
    | zero => simp
    | add _ _ ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
    | tmul u q =>
      rw [bracket_pure, bracket_pure, h v u, mul_comm q p]

theorem cut_mixed_negative_dt31 (R : V →ₗ[k] U →ₗ[k] V)
    (L : U →ₗ[k] V →ₗ[k] V) (h : ∀ v u, L u v = R v u)
    (x : V ⊗[k] Polynomial k) (y : U ⊗[k] Polynomial k) :
    (2:k)⁻¹ •
      (binary 1 (-1) 0 1 R ((polyPiece31 k).lTensor V x) (-(dpolyPiece31 k).lTensor U y) +
        binary 1 0 1 0 L (-(dpolyPiece31 k).lTensor U y) ((polyPiece31 k).lTensor V x)) =
      (dpoly31 k).lTensor V (-(bracket R x y)) := by
  have hr : binary 1 (-1) 0 1 R ((polyPiece31 k).lTensor V x) (-(dpolyPiece31 k).lTensor U y) =
      -((dpoly31 k).lTensor V (bracket R x y)) := by
    rw [map_neg, cut_mixed_right31]
  have hl : binary 1 0 1 0 L (-(dpolyPiece31 k).lTensor U y) ((polyPiece31 k).lTensor V x) =
      -((dpoly31 k).lTensor V (bracket R x y)) := by
    simp only [map_neg, LinearMap.neg_apply]
    rw [cut_mixed_left31, cut_old_bracket_flip31 R L h x y]
  rw [hr, hl, halfDouble31, map_neg]

#print axioms cut_old_bracket_flip31
#print axioms cut_mixed_negative_dt31
end HigherReconstruction.HRForms.Line
end
