import Mathlib.Algebra.Polynomial.Degree.Domain

/-! For a two-level polynomial, if the leading coefficient in the
outer variable reads as the actual inner X, its quadratic norm
cannot vanish with nonzero second coordinate. The contradiction is
in the inner degree of the leading coefficients, not the outer degree. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
universe u v
variable {A : Type u} {R : Type v} [CommRing A] [IsDomain A] [CommRing R] [IsDomain R]

theorem quadraticNorm_ne_zero_of_leading_reads_X (e : R ≃+* Polynomial A)
    (q : Polynomial R) (hlead : e q.leadingCoeff = Polynomial.X)
    (a b : Polynomial R) (hb : b ≠ 0) : a ^ 2 + q * b ^ 2 ≠ 0 := by
  intro hz
  have h : a ^ 2 = -(q * b ^ 2) := eq_neg_of_add_eq_zero_left hz
  have hco := congrArg (fun p : Polynomial R => e p.leadingCoeff) h
  have hread : e a.leadingCoeff ^ 2 = -(Polynomial.X * e b.leadingCoeff ^ 2) := by
    simpa only [Polynomial.leadingCoeff_pow, Polynomial.leadingCoeff_neg,
      Polynomial.leadingCoeff_mul, map_pow, map_neg, map_mul, hlead] using hco
  have hb0 : e b.leadingCoeff ≠ 0 := by
    intro h
    apply hb
    exact Polynomial.leadingCoeff_eq_zero.mp (e.injective (h.trans e.map_zero.symm))
  have hdeg : (e a.leadingCoeff ^ 2).natDegree =
      (-(Polynomial.X * e b.leadingCoeff ^ 2)).natDegree :=
    congrArg (fun p : Polynomial A => p.natDegree) hread
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_neg,
    Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero _ hb0),
    Polynomial.natDegree_X, Polynomial.natDegree_pow] at hdeg
  omega

#print axioms quadraticNorm_ne_zero_of_leading_reads_X
end HigherReconstruction.D5ActualAffine
end
