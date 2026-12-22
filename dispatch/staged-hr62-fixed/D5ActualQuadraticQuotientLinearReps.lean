import D5ActualQuadraticQuotientLinearArithmetic

/-! Every class in the literal monic quadratic quotient reduces to
a linear representative by the original relation, by polynomial
induction and multiplication by the original X. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open Polynomial
universe u
variable {B : Type u} [CommRing B]

private theorem monicQuadraticLinear_write_X (q : B) :
    monicQuadraticLinear q 0 1 = Ideal.Quotient.mk (monicQuadraticIdeal q) X := by
  simp [monicQuadraticLinear]

theorem monicQuadraticLinear_rep (q : B) (F : Polynomial B) :
    ∃ a b : B, monicQuadraticLinear q a b = Ideal.Quotient.mk (monicQuadraticIdeal q) F := by
  induction F using Polynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨a, b, hab⟩ := hf
    obtain ⟨c, d, hcd⟩ := hg
    refine ⟨a + c, b + d, ?_⟩
    rw [← monicQuadraticLinear_add, hab, hcd, map_add]
  | monomial n c =>
    induction n with
    | zero =>
      refine ⟨c, 0, ?_⟩
      simp [monicQuadraticLinear]
    | succ n ih =>
      obtain ⟨a, b, hab⟩ := ih
      refine ⟨-(q * b), a, ?_⟩
      calc
        monicQuadraticLinear q (-(q * b)) a =
            monicQuadraticLinear q a b * monicQuadraticLinear q 0 1 := by
          symm
          simpa using monicQuadraticLinear_mul q a b 0 1
        _ = Ideal.Quotient.mk (monicQuadraticIdeal q) (monomial n c) *
            Ideal.Quotient.mk (monicQuadraticIdeal q) X := by
          rw [hab, monicQuadraticLinear_write_X]
        _ = Ideal.Quotient.mk (monicQuadraticIdeal q) (monomial (n + 1) c) := by
          rw [← map_mul]
          apply congrArg (Ideal.Quotient.mk (monicQuadraticIdeal q))
          rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, pow_succ, mul_assoc]

theorem monicQuadraticLinear_surjective (q : B) (v : MonicQuadraticQuot q) :
    ∃ a b : B, monicQuadraticLinear q a b = v := by
  obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective v
  exact monicQuadraticLinear_rep q F

#print axioms monicQuadraticLinear_rep
#print axioms monicQuadraticLinear_surjective
end HigherReconstruction.D5ActualAffine
end
