import D5ActualQuadraticQuotientLinearArithmetic
import Mathlib.Algebra.Polynomial.Degree.Domain

/-! No nonzero linear polynomial belongs to the actual monic
quadratic principal ideal. The proof uses the degree of an exact
multiple and hence does not require a division algorithm. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open Polynomial
universe u
variable {B : Type u} [CommRing B] [IsDomain B]

theorem monicQuadraticRel_natDegree (q : B) : (monicQuadraticRel q).natDegree = 2 := by
  have hx : ((X : Polynomial B) ^ 2).natDegree = 2 := by
    rw [natDegree_pow, natDegree_X]
  have hc : (C q).natDegree < ((X : Polynomial B) ^ 2).natDegree := by
    rw [natDegree_C, hx]
    decide
  change ((X : Polynomial B) ^ 2 + C q).natDegree = 2
  exact (natDegree_add_eq_left_of_natDegree_lt hc).trans hx

theorem monicQuadraticLinear_zero_iff (q a b : B) :
    monicQuadraticLinear q a b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    let l : Polynomial B := C a + C b * X
    have hmem : l ∈ monicQuadraticIdeal q := Ideal.Quotient.eq_zero_iff_mem.mp h
    have hz : l = 0 := by
      by_contra hn
      have hdiv : monicQuadraticRel q ∣ l := Ideal.mem_span_singleton.mp hmem
      obtain ⟨f, hf⟩ := hdiv
      have hf₀ : f ≠ 0 := by
        intro hzero
        apply hn
        simpa only [hzero, mul_zero] using hf
      have hq₀ : monicQuadraticRel q ≠ 0 := by
        intro hzero
        have hd := monicQuadraticRel_natDegree q
        rw [hzero, natDegree_zero] at hd
        omega
      have he : l.natDegree = (monicQuadraticRel q * f).natDegree :=
        congrArg (fun v : Polynomial B => v.natDegree) hf
      rw [natDegree_mul hq₀ hf₀, monicQuadraticRel_natDegree] at he
      have hle : l.natDegree ≤ 1 := by
        change (C a + C b * X).natDegree ≤ 1
        apply (natDegree_add_le _ _).trans
        apply max_le
        · rw [natDegree_C]
          decide
        · by_cases hb : b = 0
          · simp [hb]
          · have hd : (C b * (X : Polynomial B)).natDegree = 1 := by
              rw [natDegree_mul (C_ne_zero.mpr hb) X_ne_zero, natDegree_C, natDegree_X]
            exact hd.le
      omega
    have h₀ : l.coeff 0 = 0 := by rw [hz, coeff_zero]
    have h₁ : l.coeff 1 = 0 := by rw [hz, coeff_zero]
    constructor
    · simpa [l, Polynomial.coeff_add, Polynomial.coeff_C_mul] using h₀
    · simpa [l, Polynomial.coeff_add, Polynomial.coeff_C_mul] using h₁
  · rintro ⟨rfl, rfl⟩
    simp [monicQuadraticLinear]

#print axioms monicQuadraticRel_natDegree
#print axioms monicQuadraticLinear_zero_iff
end HigherReconstruction.D5ActualAffine
end
