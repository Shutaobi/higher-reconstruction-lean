import D5GeoActualCartanCentralTjurinaCoeff

/-! Each of the five exact coefficient functionals vanishes on
the original Tjurina ideal and on every multiple of each relation. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl.CentralTjurina
universe u
variable (K : Type u) [Field K]

private theorem coefficient_yz_mul_zero (d : Fin 3 →₀ ℕ) (f : Raw K) (h : d 1 = 0 ∨ d 2 = 0) :
    MvPolynomial.coeff d (Y K * Z K * f) = 0 := by
  rcases h with h | h
  · rw [mul_assoc, MvPolynomial.coeff_X_mul']
    simp [Finsupp.mem_support_iff, h]
  · rw [mul_comm (Y K) (Z K), mul_assoc, MvPolynomial.coeff_X_mul']
    simp [Finsupp.mem_support_iff, h]

private theorem coefficient_pow_mul (j : Fin 3) (n : ℕ) (d : Fin 3 →₀ ℕ) (f : Raw K) :
    MvPolynomial.coeff d (MvPolynomial.X j ^ n * f) =
      if n ≤ d j then MvPolynomial.coeff (d - Finsupp.single j n) f else 0 := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul']
  simp only [Finsupp.single_le_iff, one_mul]

set_option linter.unusedSimpArgs false in
private theorem coefficients_x_mul (f : Raw K) : coefficients K (X K * f) = 0 := by
  funext j
  fin_cases j <;> simp [coefficients, MvPolynomial.coeff_X_mul', Finsupp.mem_support_iff,
    Finsupp.single_apply, yDegree, zDegree]

set_option linter.unusedSimpArgs false in
private theorem coefficients_yz_mul (f : Raw K) : coefficients K (Y K * Z K * f) = 0 := by
  funext j
  fin_cases j <;> simp [coefficients, coefficient_yz_mul_zero,
    Finsupp.single_apply, yDegree, zDegree]

set_option linter.unusedSimpArgs false in
private theorem coefficients_relation_mul (f : Raw K) : coefficients K (relation K * f) = 0 := by
  have he : relation K * f =
      Z K ^ 2 * f + MvPolynomial.C (4 : K) * (Y K ^ 3 * f) := by
    rw [relation, add_mul, mul_assoc, map_ofNat]
  have hc (d : Fin 3 →₀ ℕ) :
      MvPolynomial.coeff d (relation K * f) =
        (if 2 ≤ d 2 then MvPolynomial.coeff (d - zDegree 2) f else 0) +
        4 * (if 3 ≤ d 1 then MvPolynomial.coeff (d - yDegree 3) f else 0) := by
    rw [he, MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, coefficient_pow_mul, coefficient_pow_mul]
  funext j
  fin_cases j <;> simp [coefficients, hc, Finsupp.single_apply, yDegree, zDegree]
  all_goals ring

private def annihilator : Ideal (Raw K) where
  carrier := {p | ∀ f, coefficients K (p * f) = 0}
  zero_mem' := by intro f; simp
  add_mem' := by
    intro a b ha hb f
    change ∀ g, coefficients K (a * g) = 0 at ha
    change ∀ g, coefficients K (b * g) = 0 at hb
    change coefficients K ((a + b) * f) = 0
    rw [add_mul, map_add, ha f, hb f, add_zero]
  smul_mem' := by
    intro a b h f
    change ∀ g, coefficients K (b * g) = 0 at h
    change coefficients K ((a * b) * f) = 0
    rw [mul_comm a b, mul_assoc]
    exact h (a * f)

theorem coefficients_mem_normalIdeal {p : Raw K} (h : p ∈ normalIdeal K) :
    coefficients K p = 0 := by
  have hle : normalIdeal K ≤ annihilator K := by
    apply Ideal.span_le.mpr
    intro f hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl
    · exact coefficients_x_mul K
    · exact coefficients_yz_mul K
    · exact coefficients_relation_mul K
  have hp : ∀ f, coefficients K (p * f) = 0 := hle h
  simpa only [mul_one] using hp 1

variable [CharZero K]

theorem coefficients_mem_actualJacobianIdeal {p : Raw K} (h : p ∈ jacobianIdeal K) :
    coefficients K p = 0 := by
  rw [actualD5CentralJacobianIdeal_eq] at h
  exact coefficients_mem_normalIdeal K h

#print axioms coefficients_mem_normalIdeal
#print axioms coefficients_mem_actualJacobianIdeal
end HigherReconstruction.D5Contact.Formal.Geometry.Weyl.CentralTjurina
