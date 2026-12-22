import HigherReconstruction.DiagonalAngularStarRealGroundChamber
import HigherReconstruction.DiagonalAngularStarRealGroundDiagonal

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.RealGround
open MeasureTheory

theorem chamber_sum_integral (n : ℕ) :
    (∫ x : Fin n → ℝ, (∑ σ : Equiv.Perm (Fin n), chamber (x ∘ σ)) ∂(groundProduct n)) =
      ∑ σ : Equiv.Perm (Fin n), ∫ x : Fin n → ℝ, chamber (x ∘ σ) ∂(groundProduct n) := by
  classical
  exact integral_finset_sum Finset.univ
    (f := fun (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) => chamber (x ∘ σ))
    (fun σ _ => chamber_reorder_integrable σ)

theorem chamber_factorial_integral (n : ℕ) :
    (n.factorial : ℝ) * (∫ x : Fin n → ℝ, chamber x ∂(groundProduct n)) =
      (2 * Real.pi) ^ n := by
  classical
  calc
    _ = ∑ σ : Equiv.Perm (Fin n), ∫ x : Fin n → ℝ, chamber (x ∘ σ) ∂(groundProduct n) := by
      simp only [chamber_reorder_integral, Finset.sum_const, Finset.card_univ,
        Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    _ = ∫ x : Fin n → ℝ, (∑ σ : Equiv.Perm (Fin n), chamber (x ∘ σ)) ∂(groundProduct n) :=
      (chamber_sum_integral n).symm
    _ = ∫ x : Fin n → ℝ, distinctKernel x ∂(groundProduct n) := by simp only [chamber_partition]
    _ = ∫ x : Fin n → ℝ, kernel x ∂(groundProduct n) := diagonal_null n
    _ = _ := kernel_integral n

#print axioms chamber_sum_integral
#print axioms chamber_factorial_integral
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.RealGround
end
