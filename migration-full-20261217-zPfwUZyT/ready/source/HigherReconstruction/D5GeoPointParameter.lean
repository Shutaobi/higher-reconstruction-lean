import HigherReconstruction.D5GeoMarked

/-! Reading the actual Cartan parameter, not a test for unmarked contact.

The highest mirror detects the chosen root but does not distinguish c. In the
chosen disk coordinate the first difference is the seventh coefficient of ξ₁.
That coefficient fixes which H_c and which time are used by the marked packet.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine
open Weyl GenericDoubleRoot Singular
variable {K : Type*} [Field K]
set_option maxHeartbeats 1200000

def minusProduct (K : Type*) [Field K] : Base K :=
  (arcCore PowerSeries.C PowerSeries.X (-1) * arcCore PowerSeries.C PowerSeries.X 2) *
  (arcCore PowerSeries.C PowerSeries.X 3 * arcCore PowerSeries.C PowerSeries.X 4)

theorem first_difference (c d : K) :
    parameter c (MvPolynomial.X 0) - parameter d (MvPolynomial.X 0) =
      PowerSeries.X^7 * (PowerSeries.C (c-d) * minusProduct K) := by
  rw [parameter_X,parameter_X]
  change b1 PowerSeries.C PowerSeries.X c - b1 PowerSeries.C PowerSeries.X d = _
  let x := (PowerSeries.X : Base K)
  let b := arcCore PowerSeries.C x 1
  change x^2 * (b + PowerSeries.C c * x^5 * minusProduct K) -
    x^2 * (b + PowerSeries.C d * x^5 * minusProduct K) = x^7 * (PowerSeries.C (c-d) * minusProduct K)
  rw [map_sub]
  ring

theorem before_seventh (c d : K) (n : ℕ) (hn : n < 7) :
    PowerSeries.coeff n (parameter c (MvPolynomial.X 0)) =
    PowerSeries.coeff n (parameter d (MvPolynomial.X 0)) := by
  apply sub_eq_zero.mp
  rw [← map_sub, first_difference, PowerSeries.coeff_X_pow_mul', if_neg (Nat.not_le.mpr hn)]

theorem seventh (c d : K) :
    PowerSeries.coeff 7 (parameter c (MvPolynomial.X 0) - parameter d (MvPolynomial.X 0)) =
      (-24:K)*(c-d) := by
  have hm (u : Base K) : PowerSeries.coeff 7 (PowerSeries.X^7*u) = PowerSeries.coeff 0 u := by
    simpa using PowerSeries.coeff_X_pow_mul u 7 0
  rw [first_difference,hm]
  simp [minusProduct,arcCore]
  ring

variable [CharZero K]
theorem cartan_identifies {c d : K} (h : parameter c (MvPolynomial.X 0) =
    parameter d (MvPolynomial.X 0)) : c = d := by
  have z := seventh c d
  rw [h,sub_self,map_zero] at z
  exact sub_eq_zero.mp ((mul_eq_zero.mp z.symm).resolve_left (by norm_num))

theorem marked_parameter {c : K} {p : Cartan K →+* Base K} (h : p = parameter c) :
    (∀ i j : Fin 5, i ≠ j →
      (p (MvPolynomial.X i) - p (MvPolynomial.X j) = 0 ↔ False) ∧
      (p (MvPolynomial.X i) + p (MvPolynomial.X j) = 0 ↔ highest i j)) ∧
    (∀ d : K, p = parameter d ↔ c = d) := by
  subst p
  constructor
  · intro i j neq
    rw [parameter_X,parameter_X]
    exact unique_mirror c i j neq
  · intro d
    exact ⟨fun e => cartan_identifies (congrArg (fun p : Cartan K →+* Base K =>
      p (MvPolynomial.X 0)) e),congrArg parameter⟩

#print axioms minusProduct
#print axioms before_seventh
#print axioms first_difference
#print axioms seventh
#print axioms cartan_identifies
#print axioms marked_parameter
end HigherReconstruction.D5Contact.Formal.Geometry.Affine
