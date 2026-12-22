import HigherReconstruction.HR67OriginalEndFirstArrowLayer

/-! The power in the original End radical-square quotient is the product
of its actual Jacobson radical with itself. This uses the noncommutative
left-ideal powers and is independent of any choice of the raw comparison. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open PCDual.GZ.AdicRadical
universe u
variable (R M : Type u) [CommRing R] [AddCommGroup M] [Module R M]
local notation "Λ" => Module.End R (R × M)

theorem originalEndRadicalSquare_eq_mul :
    ((radical Λ) ^ 2 : Ideal Λ) = radical Λ * radical Λ := by
  have h₁ : ((radical Λ) ^ 1 : Ideal Λ) = radical Λ := by
    change (radical Λ) ^ Nat.succ 0 = radical Λ
    rw [Submodule.pow_succ, Submodule.pow_zero]
    apply le_antisymm
    · apply Ideal.mul_le.mpr
      intro a _ z hz
      change a • z ∈ radical Λ
      exact Submodule.smul_mem (radical Λ) a hz
    · intro z hz
      have hone : (1 : Λ) ∈ (1 : Ideal Λ) := by simp [Ideal.one_eq_top]
      simpa only [one_mul] using (Ideal.mul_mem_mul hone hz)
  change (radical Λ) ^ Nat.succ 1 = radical Λ * radical Λ
  rw [Submodule.pow_succ, h₁]

#print axioms originalEndRadicalSquare_eq_mul
end HigherReconstruction.FiniteQuotient.Recognition
end
