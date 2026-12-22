import HigherReconstruction.HHBarCFSquare
import HigherReconstruction.HHBarCFFields
import Mathlib.Algebra.MvPolynomial.Funext

/-! Finite cubic monomial probes; no topological polynomial density assumption. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Unary.Monomial.Graph.Angular
open MvPowerSeries
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.Unfold
universe u v w
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 2100000
set_option maxRecDepth 5200

def probe (s : Finset (Mon I)) (x : Mon I → k) : P k I :=
  ∑ α ∈ s, monomial α.val (-x α)

omit [CharZero k] [Fintype I] in
private theorem prod_mem (s : Finset I) (e : I → ℕ) :
    (∏ i ∈ s, (X i : P k I) ^ e i) ∈
      IsLocalRing.maximalIdeal (P k I) ^ (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha,Finset.sum_insert ha,pow_add]
    have hx : (X a : P k I) ∈ IsLocalRing.maximalIdeal (P k I) := by
      change ¬ IsUnit (X a : P k I)
      rw [MvPowerSeries.isUnit_iff_constantCoeff,constantCoeff_X]
      exact not_isUnit_zero
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hx _) ih

omit [CharZero k] [Fintype I] in
theorem probe_cubic (s : Finset (Mon I)) (x : Mon I → k) :
    probe s x ∈ IsLocalRing.maximalIdeal (P k I) ^ 3 := by
  classical
  apply Ideal.sum_mem
  intro a _
  have e := prod_mem (k:=k) a.val.support a.val
  rw [show (∑ i ∈ a.val.support, a.val i) = a.val.degree from rfl,
    ← Finsupp.prod, ← MvPowerSeries.monomial_one_eq] at e
  have h : monomial a.val (1:k) ∈ IsLocalRing.maximalIdeal (P k I) ^ 3 :=
    Ideal.pow_le_pow_right a.property e
  have hh := (IsLocalRing.maximalIdeal (P k I)^3).mul_mem_left (C (-x a)) h
  simpa only [← monomial_zero_eq_C_apply,monomial_mul_monomial,zero_add,mul_one] using hh

omit [CharZero k] [Fintype I] [DecidableEq I] in
theorem probe_eval (s : Finset (Mon I)) (x : Mon I → k) (a : Mon I) (ha : a ∈ s) :
    specialize (probe s x) a = x a := by
  classical
  rw [specialize,probe,map_sum]
  have h : (∑ j ∈ s, coeff a.val (monomial j.val (-x j))) = -x a := by
    rw [Finset.sum_eq_single_of_mem a ha]
    · exact coeff_monomial_same _ _
    · intro j hj hne
      exact coeff_monomial_ne (fun e => hne (Subtype.ext e.symm)) (-x j)
  rw [h,neg_neg]

omit [Fintype I] in
/-- Each polynomial may use a different finite probe. The independent
values assigned to distinct cubic labels include repeats via powers. -/
theorem zero_of_all_cubic {f : Poly k I}
    (h : ∀ v : P k I, v ∈ IsLocalRing.maximalIdeal (P k I)^3 →
      MvPolynomial.aeval (specialize v) f = 0) : f = 0 := by
  letI : Infinite k := Infinite.of_injective (fun n : ℕ => (n:k)) Nat.cast_injective
  apply MvPolynomial.funext
  intro x
  let v := probe f.vars x
  have e : MvPolynomial.aeval x f = MvPolynomial.aeval (specialize v) f := by
    change MvPolynomial.eval₂Hom (algebraMap k k) x f =
      MvPolynomial.eval₂Hom (algebraMap k k) (specialize v) f
    exact MvPolynomial.eval₂Hom_congr' rfl (fun j hj _ => (probe_eval f.vars x j hj).symm) rfl
  change MvPolynomial.aeval x f = MvPolynomial.aeval x (0 : Poly k I)
  rw [map_zero,e]
  exact h v (probe_cubic _ _)

#print axioms probe_cubic
#print axioms probe_eval
#print axioms zero_of_all_cubic
end HigherReconstruction.Characteristic.K.HExt.Unary.Monomial.Graph.Angular

