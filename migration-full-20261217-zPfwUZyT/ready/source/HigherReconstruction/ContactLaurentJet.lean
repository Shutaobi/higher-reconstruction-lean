import HigherReconstruction.AbsoluteLaurentExact
import Mathlib.Algebra.Polynomial.Eval.Algebra
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Nilpotent.Basic

/-! A genuine Laurent-to-polynomial lift on nilpotent jets at a nonzero
value, using the explicit geometric series for the inverse variable. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.LaurentJet

open Finset Polynomial
open scoped Polynomial

variable {k S : Type*} [Field k] [CommRing S] [Algebra k S]

def reciprocal (a : k) (n : ℕ) : k[X] :=
  C a⁻¹ * ∑ i ∈ range n, (1 - C a⁻¹ * X)^i

theorem reciprocal_eval (a : k) (n : ℕ) (x : Sˣ)
    (h : (1 - algebraMap k S a⁻¹ * (x:S))^n = 0) :
    eval₂RingHom (algebraMap k S) (x:S) (reciprocal a n) = (↑x⁻¹:S) := by
  let q : S := 1 - algebraMap k S a⁻¹ * (x:S)
  have hq : q^n = 0 := h
  have eq : (∑ i ∈ range n, q^i) * (1 - q) = 1 := by
    have e := geom_sum_mul q n
    rw [hq,zero_sub] at e
    rw [← neg_sub q 1,mul_neg,e,neg_neg]
  have E : (1:S) - q = algebraMap k S a⁻¹ * (x:S) := by unfold q; ring
  have Q : (algebraMap k S a⁻¹ * (∑ i ∈ range n, q^i)) * (x:S) = 1 := by
    rw [← (calc (∑ i ∈ range n, q^i) * (1-q) = (∑ i ∈ range n, q^i) *
        (algebraMap k S a⁻¹ * (x:S)) := congrArg _ E
      _ = (algebraMap k S a⁻¹ * (∑ i ∈ range n, q^i)) * (x:S) := by ring),eq]
  have Ev : eval₂RingHom (algebraMap k S) (x:S) (reciprocal a n) =
      algebraMap k S a⁻¹ * (∑ i ∈ range n, q^i) := by
    unfold reciprocal
    rw [map_mul,map_sum]
    simp [q]
  apply (Units.mul_left_inj x).mp
  rw [Ev,Q]
  simp

def monomial (a : k) (n : ℕ) : ℤ → k[X]
  | .ofNat m => X^m
  | .negSucc m => reciprocal a n ^ (m+1)

theorem monomial_eval (a : k) (n : ℕ) (x : Sˣ)
    (h : (1 - algebraMap k S a⁻¹ * (x:S))^n = 0) (m : ℤ) :
    eval₂RingHom (algebraMap k S) (x:S) (monomial a n m) = (↑(x^m):S) := by
  cases m with
  | ofNat m => simp [monomial]
  | negSucc m =>
    rw [monomial,map_pow,reciprocal_eval a n x h]
    simp [zpow_negSucc]

def liftFinite (a : k) (n : ℕ) (f : AbsoluteFixture.Laurent k) : k[X] :=
  f.sum (fun m c => C c * monomial a n m)

theorem liftFinite_eval (a : k) (n : ℕ) (x : Sˣ)
    (h : (1 - algebraMap k S a⁻¹ * (x:S))^n = 0) (f : AbsoluteFixture.Laurent k) :
    eval₂RingHom (algebraMap k S) (x:S) (liftFinite a n f) =
      f.sum (fun m c => algebraMap k S c * (↑(x^m):S)) := by
  unfold liftFinite Finsupp.sum
  rw [map_sum]
  apply sum_congr rfl
  intro m _
  rw [map_mul,monomial_eval a n x h]
  simp

def powerIdeal (k : Type*) [Field k] (n : ℕ) : Ideal k[X] :=
  Ideal.span {X^n}

abbrev Jet (k : Type*) [Field k] (n : ℕ) := k[X] ⧸ powerIdeal k n

def epsilon (k : Type*) [Field k] (n : ℕ) : Jet k n :=
  Ideal.Quotient.mk (powerIdeal k n) X

theorem epsilon_pow (n : ℕ) : epsilon k n ^ n = 0 := by
  unfold epsilon
  rw [← map_pow,Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (by simp)

theorem point_unit (a : k) (ha : a ≠ 0) (n : ℕ) :
    IsUnit (algebraMap k (Jet k n) a + epsilon k n) :=
  (show IsNilpotent (epsilon k n) from ⟨n,epsilon_pow n⟩).isUnit_add_left_of_commute
    ((isUnit_iff_ne_zero.mpr ha).map (algebraMap k (Jet k n))) (Commute.all _ _)

def point (a : k) (ha : a ≠ 0) (n : ℕ) : (Jet k n)ˣ := (point_unit a ha n).unit

theorem point_eval (a : k) (ha : a ≠ 0) (n : ℕ) (f : AbsoluteFixture.Laurent k) :
    eval₂RingHom (algebraMap k (Jet k n)) ((point a ha n : (Jet k n)ˣ):Jet k n) (liftFinite a n f) =
      f.sum (fun m c => algebraMap k (Jet k n) c * (↑((point a ha n)^m):Jet k n)) := by
  apply liftFinite_eval
  change (1 - algebraMap k (Jet k n) a⁻¹ * ((point_unit a ha n).unit : Jet k n))^n = 0
  rw [IsUnit.unit_spec,mul_add]
  have e : algebraMap k (Jet k n) a⁻¹ * algebraMap k (Jet k n) a = 1 := by
    rw [← map_mul,inv_mul_cancel₀ ha,map_one]
  rw [e,sub_add_cancel_left,← neg_mul,mul_pow,epsilon_pow,mul_zero]

#print axioms reciprocal_eval
#print axioms liftFinite_eval
#print axioms point_eval
end HigherReconstruction.ContactFormal.LaurentJet
