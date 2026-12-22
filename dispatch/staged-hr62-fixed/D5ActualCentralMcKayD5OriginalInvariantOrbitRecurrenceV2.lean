import D5ActualCentralMcKayD5OriginalInvariantOrbitGenerators

/-! The finite recurrence on the actual original constants and marked
central elements. The lifts are explicit elements of the unchanged
quotient; this does not use closure or infinite sums. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
universe u
variable (K : Type u) [Field K]
local notation "Q" => OriginalD5DuValRing K

private def originalD5CentralOrbitRecur (i : K) (a₀ a₁ : Q) : ℕ → Q
  | 0 => a₀
  | 1 => a₁
  | k + 2 =>
    originalD5CentralOrbitSum K i * originalD5CentralOrbitRecur i a₀ a₁ (k + 1) -
      originalD5CentralOrbitU K ^ 3 * originalD5CentralOrbitRecur i a₀ a₁ k

def originalD5CentralOrbitPlus (i : K) : ℕ → Q :=
  originalD5CentralOrbitRecur K i 2 (originalD5CentralOrbitSum K i)

def originalD5CentralOrbitMinus (i : K) : ℕ → Q :=
  originalD5CentralOrbitRecur K i 0 (originalD5CentralOrbitDiff K)

variable [CharZero K] (i : K) (hi : i ^ 2 = -1)
local notation "f" => originalD5DuValMcKayRead K i hi
local notation "T" => originalD5UpperOrbitT K
local notation "A" => originalD5UpperOrbitA K
local notation "B" => originalD5UpperOrbitB K

private theorem originalD5CentralOrbitRecur_read (a₀ a₁ : Q) (x y : D5McKayUpperRing K)
    (h₀ : f a₀ = x + y) (h₁ : f a₁ = x * A + y * B) :
    ∀ k : ℕ, f (originalD5CentralOrbitRecur K i a₀ a₁ k) = x * A ^ k + y * B ^ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _ | k
    · change f a₀ = x * A ^ (0 : ℕ) + y * B ^ (0 : ℕ)
      simpa only [pow_zero, mul_one] using h₀
    rcases k with _ | k
    · change f a₁ = x * A ^ (1 : ℕ) + y * B ^ (1 : ℕ)
      simpa only [pow_one] using h₁
    have hnext := ih (k + 1) (Nat.lt_succ_self (k + 1))
    have hprev := ih k (Nat.lt_trans (Nat.lt_succ_self k) (Nat.lt_succ_self (k + 1)))
    change f (originalD5CentralOrbitSum K i * originalD5CentralOrbitRecur K i a₀ a₁ (k + 1) -
      originalD5CentralOrbitU K ^ 3 * originalD5CentralOrbitRecur K i a₀ a₁ k) =
      x * A ^ (k + 2) + y * B ^ (k + 2)
    rw [map_sub, map_mul, map_mul, originalD5CentralOrbitSum_read K i hi,
      originalD5CentralOrbitU_cubed_read K i hi, hnext, hprev]
    simp only [pow_succ]
    ring

theorem originalD5CentralOrbitPlus_read (k : ℕ) :
    f (originalD5CentralOrbitPlus K i k) = A ^ k + B ^ k := by
  have h₀ : f (2 : Q) = (1 : D5McKayUpperRing K) + 1 := by
    calc
      _ = f (1 + 1) := congrArg (fun a : Q => f a) (one_add_one_eq_two : (1 : Q) + 1 = 2).symm
      _ = _ := by rw [map_add, map_one]
  have h₁ : f (originalD5CentralOrbitSum K i) = 1 * A + 1 * B := by
    simpa only [one_mul] using originalD5CentralOrbitSum_read K i hi
  simpa only [originalD5CentralOrbitPlus, one_mul] using
    (originalD5CentralOrbitRecur_read K i hi 2 (originalD5CentralOrbitSum K i) 1 1 h₀ h₁ k)

theorem originalD5CentralOrbitMinus_read (k : ℕ) :
    f (originalD5CentralOrbitMinus K i k) = T * (A ^ k - B ^ k) := by
  have h₀ : f (0 : Q) = T + (-T) := by simp
  have h₁ : f (originalD5CentralOrbitDiff K) = T * A + (-T) * B := by
    calc
      _ = T * (A - B) := originalD5CentralOrbitDiff_read K i hi
      _ = _ := by ring
  calc
    _ = T * A ^ k + (-T) * B ^ k :=
      originalD5CentralOrbitRecur_read K i hi 0 (originalD5CentralOrbitDiff K) T (-T) h₀ h₁ k
    _ = _ := by ring

#print axioms originalD5CentralOrbitPlus_read
#print axioms originalD5CentralOrbitMinus_read
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
end
