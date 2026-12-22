import HigherReconstruction.DiagonalSection31DROriginalOmegaOnePolynomialFace31
import HigherReconstruction.HRFormsComm

/-! The original time derivation on literal Ω₁ in the same chart as its
two endpoint maps. Neither completed MC nor model recognition is assumed. -/
noncomputable section
namespace HigherReconstruction.HRForms.Line
variable {k : Type} [Field k]

abbrev dtime31 (k : Type) [Field k] : Forms k 1 := x k (0 : Fin 2) true

theorem poly_hom31 (p : Polynomial k) : Hom 0 (poly31 k p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact Hom.plus hp hq
  | monomial m c =>
    have hC : Hom 0 (poly31 k (Polynomial.C c)) := by
      simp only [poly31, Polynomial.aeval_C]
      exact Hom.scalar c
    have hX : Hom 0 (poly31 k Polynomial.X) := by
      simp only [poly31, Polynomial.aeval_X, time31]
      exact Hom.time (0 : Fin 2)
    have hpow : ∀ n : ℕ, Hom 0 ((poly31 k Polynomial.X) ^ n) := by
      intro n
      induction n with
      | zero =>
        simpa only [pow_zero, map_one] using
          (Hom.scalar (n:=1) (1:k) : Hom 0 (algebraMap k (Forms k 1) 1))
      | succ n ih =>
        rw [pow_succ]
        exact Hom.times ih hX
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
    exact Hom.times hC (hpow m)

private theorem d_poly_mul31 (p q : Polynomial k)
    (hp : d k 1 (poly31 k p) = poly31 k (Polynomial.derivative p) * dtime31 k)
    (hq : d k 1 (poly31 k q) = poly31 k (Polynomial.derivative q) * dtime31 k) :
    d k 1 (poly31 k (p*q)) = poly31 k (Polynomial.derivative (p*q)) * dtime31 k := by
  have hpar : parity k 1 (poly31 k p) = poly31 k p := by
    simpa [HigherReconstruction.OddRoof.DiscChart.Weight.χ] using
      (poly_hom31 p).sign
  have hcomm : dtime31 k * poly31 k q = poly31 k q * dtime31 k := by
    have ht : Hom 1 (dtime31 k) := Hom.form (0 : Fin 2)
    simpa [HigherReconstruction.OddRoof.DiscChart.Weight.χ] using
      ht.comm (poly_hom31 q)
  rw [map_mul, d_mul, hp, hq, hpar, mul_assoc (poly31 k (Polynomial.derivative p)),
    hcomm, Polynomial.derivative_mul, map_add, map_mul, map_mul, add_mul, mul_assoc,
    mul_assoc]

/-- The old polynomial derivative is precisely the vertical differential,
with the coefficient placed before (dt_0) in the original forms algebra. -/
theorem d_poly31 (p : Polynomial k) :
    d k 1 (poly31 k p) = poly31 k (Polynomial.derivative p) * dtime31 k := by
  have dC (c : k) : d k 1 (poly31 k (Polynomial.C c)) =
      poly31 k (Polynomial.derivative (Polynomial.C c)) * dtime31 k := by
    simp [poly31]
  have dX : d k 1 (poly31 k Polynomial.X) =
      poly31 k (Polynomial.derivative (Polynomial.X : Polynomial k)) * dtime31 k := by
    simp [poly31, time31, dtime31]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, add_mul]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    have hpow : ∀ m : ℕ, d k 1 (poly31 k (Polynomial.X ^ m)) =
        poly31 k (Polynomial.derivative ((Polynomial.X : Polynomial k) ^ m)) * dtime31 k := by
      intro m
      induction m with
      | zero =>
        have hUnit : d k 1 (1 : Forms k 1) = 0 := by
          simpa only [map_one] using (d_c (n:=1) (1:k))
        simp only [pow_zero, map_one, Polynomial.derivative_one, map_zero, zero_mul, hUnit]
      | succ m ih =>
        rw [pow_succ]
        exact d_poly_mul31 (Polynomial.X ^ m) Polynomial.X ih dX
    exact d_poly_mul31 (Polynomial.C c) (Polynomial.X ^ n) (dC c) (hpow n)

#print axioms poly_hom31
#print axioms d_poly31
end HigherReconstruction.HRForms.Line
end
