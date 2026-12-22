import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! A genuine pivot fibre fixes the original Ẑ. The actual polynomial
read q·B(pq)−((pq−b)²+Ẑ) does not vanish identically, for any values of
the base coefficients. Test (p,q)=(1,s),(−1,−s) and s=0,±1. -/
namespace HigherReconstruction.D5ActualAffine
universe u
variable {F : Type u} [Field F] [CharZero F]

private theorem actualPivotFibre_even_part (s w u : F)
    (h₁ : s * w - u = 0) (h₂ : (-s) * w - u = 0) : u = 0 := by
  have hz : (2 : F) * u = 0 := by
    calc
      _ = -((s * w - u) + ((-s) * w - u)) := by ring
      _ = 0 := by rw [h₁, h₂, add_zero, neg_zero]
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

theorem actualPivotFibre_nonzero_read (b Z : F) (B : F → F) (g : F → F → F)
    (read : ∀ p q, g p q = q * B (p * q) - ((p * q - b) ^ 2 + Z)) :
    ∃ p q, g p q ≠ 0 := by
  by_contra h
  have zero (p q : F) : g p q = 0 := by
    by_contra e
    exact h ⟨p, q, e⟩
  have even (s : F) : (s - b) ^ 2 + Z = 0 := by
    have h₁ := zero 1 s
    have h₂ := zero (-1) (-s)
    rw [read, one_mul] at h₁
    rw [read, neg_mul_neg, one_mul] at h₂
    exact actualPivotFibre_even_part s (B s) ((s - b) ^ 2 + Z) h₁ h₂
  have he : (2 : F) = 0 := by
    calc
      _ = ((1 - b) ^ 2 + Z) + ((-1 - b) ^ 2 + Z) - 2 * ((0 - b) ^ 2 + Z) := by ring
      _ = 0 := by rw [even 1, even (-1), even 0]; ring
  exact (by norm_num : (2 : F) ≠ 0) he

#print axioms actualPivotFibre_nonzero_read
end HigherReconstruction.D5ActualAffine
