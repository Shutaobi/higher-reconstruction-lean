import HigherReconstruction.DiagonalAngularStarRealGroundFubini
import HigherReconstruction.DiagonalAngularStarRealGroundCollision

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.RealGround
open MeasureTheory

private theorem ae_no_split_collision {n : ℕ} (i : Fin (n + 1)) (j : Fin n) :
    ∀ᵐ x ∂(groundProduct (n + 1)), x i ≠ x (i.succAbove j) := by
  apply ae_iff.2
  simpa only [ne_eq, not_not, RealGroundCollision.collisionAt] using
    RealGroundCollision.collision_coordinate_null i j

theorem ae_injective (n : ℕ) :
    ∀ᵐ x ∂(groundProduct n), Function.Injective x := by
  cases n with
  | zero =>
      exact Filter.Eventually.of_forall fun _ i _ _ => Fin.elim0 i
  | succ m =>
      have h : ∀ᵐ x ∂(groundProduct (m + 1)), ∀ p : Fin (m + 1) × Fin m,
          x p.1 ≠ x (p.1.succAbove p.2) :=
        ae_all_iff.2 fun p => ae_no_split_collision p.1 p.2
      filter_upwards [h] with x hx
      intro i k heq
      by_contra hne
      have hki : k ≠ i := fun e => hne e.symm
      obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hki
      exact hx (i, j) (heq.trans (congrArg x hj).symm)

theorem noninjective_null (n : ℕ) :
    groundProduct n {x : Fin n → ℝ | ¬ Function.Injective x} = 0 :=
  ae_iff.1 (ae_injective n)

theorem distinctKernel_ae_eq_kernel (n : ℕ) :
    (fun x : Fin n → ℝ => distinctKernel x) =ᵐ[groundProduct n]
      (fun x : Fin n → ℝ => kernel x) := by
  filter_upwards [ae_injective n] with x hx
  simp only [distinctKernel, if_pos hx]

theorem diagonal_null (n : ℕ) :
    (∫ x : Fin n → ℝ, distinctKernel x ∂(groundProduct n)) =
      ∫ x : Fin n → ℝ, kernel x ∂(groundProduct n) :=
  integral_congr_ae (distinctKernel_ae_eq_kernel n)

#print axioms ae_injective
#print axioms noninjective_null
#print axioms diagonal_null
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.RealGround
end
