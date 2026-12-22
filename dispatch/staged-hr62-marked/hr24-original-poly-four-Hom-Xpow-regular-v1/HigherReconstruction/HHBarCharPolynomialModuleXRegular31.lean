import HigherReconstruction.HHBarCharSplicePolynomial

/-! The genuine shift on coefficients in PolynomialModule, before any
quotient or completion. Multiplication by X^N loses no coefficient. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Prism

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

theorem polynomialModule_X_coeff_succ31 (P : PolynomialModule k V) (r : ℕ) :
    (((_root_.Polynomial.X : _root_.Polynomial k) • P) : PolynomialModule k V) (r + 1) = P r := by
  rw [show (_root_.Polynomial.X : _root_.Polynomial k) = _root_.Polynomial.monomial 1 1 by
      simp [← _root_.Polynomial.C_mul_X_pow_eq_monomial],
    PolynomialModule.monomial_smul_apply, if_pos (show 1 ≤ r + 1 by omega),
    show (r + 1) - 1 = r by omega, one_smul]

theorem polynomialModule_XPow_coeff_add31 (P : PolynomialModule k V) (r N : ℕ) :
    (((_root_.Polynomial.X : _root_.Polynomial k)^N • P) : PolynomialModule k V) (r + N) = P r := by
  induction N with
  | zero => simp only [pow_zero, one_smul, Nat.add_zero]
  | succ N ih =>
    calc
      _ = (((_root_.Polynomial.X : _root_.Polynomial k)^N • P) : PolynomialModule k V) (r + N) := by
        rw [pow_succ', mul_smul]
        exact polynomialModule_X_coeff_succ31 ((_root_.Polynomial.X : _root_.Polynomial k)^N • P)
          (r + N)
      _ = P r := ih

theorem polynomialModule_XPow_regular31 (N : ℕ) :
    Function.Injective (fun P : PolynomialModule k V => (_root_.Polynomial.X : _root_.Polynomial k)^N • P) := by
  intro P Q h
  apply Finsupp.ext
  intro r
  exact (polynomialModule_XPow_coeff_add31 P r N).symm.trans
    ((congrArg (fun B : PolynomialModule k V => B (r + N)) h).trans
      (polynomialModule_XPow_coeff_add31 Q r N))

#print axioms polynomialModule_X_coeff_succ31
#print axioms polynomialModule_XPow_coeff_add31
#print axioms polynomialModule_XPow_regular31
end HigherReconstruction.Characteristic.DiagonalBar.Prism
