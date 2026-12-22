import D5ActualCentralMcKayD5AmbientInvariantOrbitRecur
import D5ActualCentralMcKayD5OriginalInvariantOrbitRecurrence

/-! The actual Du Val quotient takes the ambient recurrence to the
already named original quotient recurrence, with both seeds fixed.
The resulting comparison uses the very same upper substitution. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
universe u
variable (K : Type u) [Field K]
local notation "R" => Chart.Ring3 K
local notation "Q" => OriginalD5DuValRing K
local notation "q" => Ideal.Quotient.mk (originalD5DuValIdeal K)

theorem originalD5AmbientOrbitU_quot_read :
    q (originalD5AmbientOrbitU K) = originalD5CentralOrbitU K := rfl

theorem originalD5AmbientOrbitSum_quot_read (i : K) :
    q (originalD5AmbientOrbitSum K i) = originalD5CentralOrbitSum K i := by
  rw [originalD5AmbientOrbitSum, originalD5CentralOrbitSum, map_mul]

theorem originalD5AmbientOrbitDiff_quot_read :
    q (originalD5AmbientOrbitDiff K) = originalD5CentralOrbitDiff K := by
  rw [originalD5AmbientOrbitDiff, originalD5CentralOrbitDiff, map_mul]

private theorem originalD5AmbientOrbitRecur_quot_from_equations
    (i : K) (a₀ a₁ : R) (v : ℕ → Q) (h₀ : v 0 = q a₀) (h₁ : v 1 = q a₁)
    (hs : ∀ k : ℕ, v (k + 2) =
      originalD5CentralOrbitSum K i * v (k + 1) - originalD5CentralOrbitU K ^ 3 * v k) :
    ∀ k : ℕ, q (originalD5AmbientOrbitRecur K i a₀ a₁ k) = v k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _ | k
    · exact h₀.symm
    rcases k with _ | k
    · exact h₁.symm
    have hn := ih (k + 1) (Nat.lt_succ_self (k + 1))
    have hp := ih k (Nat.lt_trans (Nat.lt_succ_self k) (Nat.lt_succ_self (k + 1)))
    rw [originalD5AmbientOrbitRecur_step K, hs k, map_sub, map_mul, map_mul, map_pow,
      originalD5AmbientOrbitSum_quot_read K i, originalD5AmbientOrbitU_quot_read K, hn, hp]

theorem originalD5AmbientOrbitPlus_quot_read (i : K) (k : ℕ) :
    q (originalD5AmbientOrbitPlus K i k) = originalD5CentralOrbitPlus K i k := by
  refine originalD5AmbientOrbitRecur_quot_from_equations K i 2 (originalD5AmbientOrbitSum K i)
    (originalD5CentralOrbitPlus K i) ?_ ?_ (fun _ => rfl) k
  · change (2 : Q) = q (2 : R)
    exact (map_ofNat q 2).symm
  · exact (originalD5AmbientOrbitSum_quot_read K i).symm

theorem originalD5AmbientOrbitMinus_quot_read (i : K) (k : ℕ) :
    q (originalD5AmbientOrbitMinus K i k) = originalD5CentralOrbitMinus K i k := by
  refine originalD5AmbientOrbitRecur_quot_from_equations K i 0 (originalD5AmbientOrbitDiff K)
    (originalD5CentralOrbitMinus K i) ?_ ?_ (fun _ => rfl) k
  · change (0 : Q) = q (0 : R)
    exact (map_zero q).symm
  · exact (originalD5AmbientOrbitDiff_quot_read K).symm

theorem originalD5McKayUpperAmbient_eq_quotientRead [CharZero K] (i : K) (hi : i ^ 2 = -1)
    (w : R) :
    originalD5McKayUpperAmbient K i w = originalD5DuValMcKayRead K i hi (q w) := rfl

#print axioms originalD5AmbientOrbitU_quot_read
#print axioms originalD5AmbientOrbitSum_quot_read
#print axioms originalD5AmbientOrbitDiff_quot_read
#print axioms originalD5AmbientOrbitPlus_quot_read
#print axioms originalD5AmbientOrbitMinus_quot_read
#print axioms originalD5McKayUpperAmbient_eq_quotientRead
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
end
