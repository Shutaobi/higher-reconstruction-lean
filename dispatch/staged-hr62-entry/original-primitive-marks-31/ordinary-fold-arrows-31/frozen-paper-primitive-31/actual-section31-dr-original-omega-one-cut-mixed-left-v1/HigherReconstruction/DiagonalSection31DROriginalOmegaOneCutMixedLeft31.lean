import HigherReconstruction.DiagonalSection31DROriginalOmegaOneCutOneForm31
import HigherReconstruction.HRFormsComm

/-! The native left mixed face on the same polynomial interval tensors.
Move the polynomial past the one-form with its true exterior-degree sign;
the remaining coefficient sign belongs to the shifted Lie bracket. -/
noncomputable section
namespace HigherReconstruction.HRForms.Line
open HigherReconstruction.OddRoof.CompletedInterval
open HigherReconstruction.OddRoof.DiscChart.Weight (χ)
open scoped TensorProduct
variable {k V U W : Type} [Field k]
  [AddCommGroup V] [Module k V] [AddCommGroup U] [Module k U]
  [AddCommGroup W] [Module k W]

theorem cut_mixed_left31 (F : U →ₗ[k] V →ₗ[k] W)
    (y : U ⊗[k] Polynomial k) (x : V ⊗[k] Polynomial k) :
    binary 1 0 1 0 F ((dpolyPiece31 k).lTensor U y) ((polyPiece31 k).lTensor V x) =
      (dpoly31 k).lTensor W (bracket F y x) := by
  induction y with
  | zero => simp
  | add _ _ ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | tmul u q =>
    induction x with
    | zero => simp
    | add _ _ ha hb => simp only [map_add, ha, hb]
    | tmul v p =>
      rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, binary_pure,
        bracket_pure, LinearMap.lTensor_tmul]
      simp only [mul_zero, show χ k 0 = 1 by simp [χ], one_smul]
      change F u v ⊗ₜ[k] ((poly31 k q * dtime31 k) * poly31 k p) =
        F u v ⊗ₜ[k] (poly31 k (q*p) * dtime31 k)
      have ht : Hom 1 (dtime31 k) := Hom.form (0 : Fin 2)
      have hc : dtime31 k * poly31 k p = poly31 k p * dtime31 k := by
        simpa [χ] using ht.comm (poly_hom31 p)
      rw [mul_assoc, hc, map_mul, mul_assoc]

#print axioms cut_mixed_left31
end HigherReconstruction.HRForms.Line
end
