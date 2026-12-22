import D5ActualQuadraticQuotientLinearReps

/-! Sign involution of the fixed principal monic quotient. This is
the coefficient-fixed check needed before passing to fractions in
the original Wire normality argument. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine

open Polynomial

universe u
variable {B : Type u} [CommRing B]

def monicQuadraticConjugate (q : B) : MonicQuadraticQuot q →+* MonicQuadraticQuot q := by
  let m : Polynomial B →+* MonicQuadraticQuot q := Ideal.Quotient.mk (monicQuadraticIdeal q)
  let x : MonicQuadraticQuot q := m X
  let f : Polynomial B →+* MonicQuadraticQuot q := Polynomial.eval₂RingHom (m.comp C) (-x)
  have h : f (monicQuadraticRel q) = 0 := by
    change (monicQuadraticRel q).eval₂ (m.comp C) (-x) = 0
    simp only [monicQuadraticRel, Polynomial.eval₂_add, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C, RingHom.comp_apply, neg_sq]
    rw [show x ^ 2 = -m (C q) from monicQuadratic_X_sq q, neg_add_cancel]
  have hI : monicQuadraticIdeal q ≤ RingHom.ker f :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (RingHom.mem_ker.mpr h))
  exact Ideal.Quotient.lift (monicQuadraticIdeal q) f (fun p hp => RingHom.mem_ker.mp (hI hp))

theorem monicQuadraticConjugate_linear (q a b : B) :
    monicQuadraticConjugate q (monicQuadraticLinear q a b) =
      monicQuadraticLinear q a (-b) := by
  let m : Polynomial B →+* MonicQuadraticQuot q := Ideal.Quotient.mk (monicQuadraticIdeal q)
  change (C a + C b * X).eval₂ (m.comp C) (-(m X)) = m (C a + C (-b) * X)
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X,
    Polynomial.eval₂_C, RingHom.comp_apply, map_add, map_mul, map_neg]
  ring

theorem monicQuadraticConjugate_involutive (q : B) : Function.Involutive (monicQuadraticConjugate q) := by
  intro w
  obtain ⟨a, b, rfl⟩ := monicQuadraticLinear_surjective q w
  rw [monicQuadraticConjugate_linear, monicQuadraticConjugate_linear, neg_neg]

def monicQuadraticConjugateEquiv (q : B) : MonicQuadraticQuot q ≃+* MonicQuadraticQuot q :=
  { monicQuadraticConjugate q with
    invFun := monicQuadraticConjugate q
    left_inv := monicQuadraticConjugate_involutive q
    right_inv := monicQuadraticConjugate_involutive q }

#print axioms monicQuadraticConjugate_linear
#print axioms monicQuadraticConjugateEquiv

end HigherReconstruction.D5ActualAffine
end
