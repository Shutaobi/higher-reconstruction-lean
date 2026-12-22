import HigherReconstruction.HHBarCharPolynomialModuleXRegular31
import Mathlib.Data.Finsupp.Basic

/-! Exact deformation-parameter division in the original PolynomialModule.
The tail and the remainder are coefficient formulas, with no cohomology input. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Prism

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

def polynomialModule_XPow_tail31 (P : PolynomialModule k V) (N : ℕ) : PolynomialModule k V :=
  Finsupp.comapDomain (fun r : ℕ => r + N) P
    (show Function.Injective (fun r : ℕ => r + N) from by
      intro a b e
      change a + N = b + N at e
      omega).injOn

theorem polynomialModule_XPow_tail_apply31 (P : PolynomialModule k V) (r N : ℕ) :
    polynomialModule_XPow_tail31 P N r = P (r + N) := rfl

theorem polynomialModule_XPow_coeff_below31 (P : PolynomialModule k V) (r N : ℕ) (hr : r < N) :
    (((_root_.Polynomial.X : _root_.Polynomial k)^N • P) : PolynomialModule k V) r = 0 := by
  rw [show (_root_.Polynomial.X : _root_.Polynomial k)^N = _root_.Polynomial.monomial N 1 by
      simp [← _root_.Polynomial.C_mul_X_pow_eq_monomial],
    PolynomialModule.monomial_smul_apply, if_neg (show ¬ N ≤ r by omega)]

theorem polynomialModule_XPow_scaledTail_coeff31 (P : PolynomialModule k V) (r N : ℕ) :
    (((_root_.Polynomial.X : _root_.Polynomial k)^N • polynomialModule_XPow_tail31 P N) :
      PolynomialModule k V) r = if r < N then 0 else P r := by
  by_cases hr : r < N
  · rw [if_pos hr]
    exact polynomialModule_XPow_coeff_below31 _ r N hr
  · rw [if_neg hr]
    have e : r - N + N = r := Nat.sub_add_cancel (by omega)
    calc
      _ = (((_root_.Polynomial.X : _root_.Polynomial k)^N • polynomialModule_XPow_tail31 P N) :
          PolynomialModule k V) (r - N + N) :=
        congrArg (fun j : ℕ => (((_root_.Polynomial.X : _root_.Polynomial k)^N •
          polynomialModule_XPow_tail31 P N) : PolynomialModule k V) j) e.symm
      _ = polynomialModule_XPow_tail31 P N (r - N) :=
        polynomialModule_XPow_coeff_add31 _ (r - N) N
      _ = P r := (polynomialModule_XPow_tail_apply31 P (r - N) N).trans (congrArg (fun j : ℕ => P j) e)

theorem polynomialModule_XPow_remainder_coeff31 (P : PolynomialModule k V) (r N : ℕ) :
    ((P - (_root_.Polynomial.X : _root_.Polynomial k)^N • polynomialModule_XPow_tail31 P N) :
      PolynomialModule k V) r = if r < N then P r else 0 := by
  rw [Finsupp.sub_apply, polynomialModule_XPow_scaledTail_coeff31]
  by_cases hr : r < N <;> simp [hr]

theorem polynomialModule_XPow_divides_iff_low_zero31 (P : PolynomialModule k V) (N : ℕ) :
    (∃ Q : PolynomialModule k V, (_root_.Polynomial.X : _root_.Polynomial k)^N • Q = P) ↔
      ∀ r : ℕ, r < N → P r = 0 := by
  constructor
  · rintro ⟨Q, rfl⟩ r hr
    exact polynomialModule_XPow_coeff_below31 Q r N hr
  · intro h
    refine ⟨polynomialModule_XPow_tail31 P N, ?_⟩
    apply Finsupp.ext
    intro r
    rw [polynomialModule_XPow_scaledTail_coeff31]
    by_cases hr : r < N
    · rw [if_pos hr, h r hr]
    · rw [if_neg hr]

#print axioms polynomialModule_XPow_tail_apply31
#print axioms polynomialModule_XPow_remainder_coeff31
#print axioms polynomialModule_XPow_divides_iff_low_zero31
end HigherReconstruction.Characteristic.DiagonalBar.Prism
