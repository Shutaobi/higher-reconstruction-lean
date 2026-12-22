import D5ActualQuadraticQuotientLinearReps
import D5ActualQuadraticQuotientLinearKernel

/-! The exact principal quotient is a domain when its quadratic
norm cannot vanish away from the zero second coordinate. This
uses only the proved linear-write arithmetic and kernel. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
universe u
variable {B : Type u} [CommRing B] [IsDomain B]

theorem monicQuadraticQuot_eq_zero_or_eq_zero (q : B)
    (hnorm : ∀ (a b : B), b ≠ 0 → a ^ 2 + q * b ^ 2 ≠ 0)
    {ξ ζ : MonicQuadraticQuot q} (h : ξ * ζ = 0) : ξ = 0 ∨ ζ = 0 := by
  obtain ⟨a, b, rfl⟩ := monicQuadraticLinear_surjective q ξ
  obtain ⟨c, d, rfl⟩ := monicQuadraticLinear_surjective q ζ
  rw [monicQuadraticLinear_mul] at h
  obtain ⟨h₁, h₂⟩ := (monicQuadraticLinear_zero_iff _ _ _).mp h
  by_cases hb : b = 0
  · by_cases ha : a = 0
    · exact Or.inl ((monicQuadraticLinear_zero_iff _ _ _).mpr ⟨ha, hb⟩)
    · have hc0 : a * c = 0 := by simpa [hb] using h₁
      have hd0 : a * d = 0 := by simpa [hb] using h₂
      exact Or.inr ((monicQuadraticLinear_zero_iff _ _ _).mpr
        ⟨(mul_eq_zero.mp hc0).resolve_left ha, (mul_eq_zero.mp hd0).resolve_left ha⟩)
  · have hN : (a ^ 2 + q * b ^ 2) * d = 0 := by
      calc
        (a ^ 2 + q * b ^ 2) * d = a * (a * d + b * c) - b * (a * c - q * b * d) := by ring
        _ = 0 := by simp [h₁, h₂]
    have hd := (mul_eq_zero.mp hN).resolve_left (hnorm a b hb)
    have hc0 : b * c = 0 := by simpa [hd] using h₂
    exact Or.inr ((monicQuadraticLinear_zero_iff _ _ _).mpr
      ⟨(mul_eq_zero.mp hc0).resolve_left hb, hd⟩)

theorem monicQuadraticQuot_isDomain (q : B)
    (hnorm : ∀ (a b : B), b ≠ 0 → a ^ 2 + q * b ^ 2 ≠ 0) :
    IsDomain (MonicQuadraticQuot q) := by
  have hlinear : monicQuadraticLinear q 1 0 = 1 := by simp [monicQuadraticLinear]
  have hone : (1 : MonicQuadraticQuot q) ≠ 0 := by
    intro h
    have hh : monicQuadraticLinear q 1 0 = 0 := hlinear.trans h
    exact one_ne_zero ((monicQuadraticLinear_zero_iff _ _ _).mp hh).1
  letI : Nontrivial (MonicQuadraticQuot q) := nontrivial_of_ne 1 0 hone
  letI : NoZeroDivisors (MonicQuadraticQuot q) := ⟨fun h =>
    monicQuadraticQuot_eq_zero_or_eq_zero q hnorm h⟩
  exact NoZeroDivisors.to_isDomain _

#print axioms monicQuadraticQuot_eq_zero_or_eq_zero
#print axioms monicQuadraticQuot_isDomain
end HigherReconstruction.D5ActualAffine
end
