import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-! The literal coefficient ring of a polynomial twist reduced modulo
`X^N`. These operations are computed in the quotient ring, not in a
separate modeled array of coefficients. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Prism

universe u
variable (k : Type u) [CommRing k] (N : ℕ)

def relativeJetIdeal : Ideal (Polynomial k) :=
  Ideal.span ({(Polynomial.X : Polynomial k)^N} : Set (Polynomial k))

abbrev RelativeJetRing := Polynomial k ⧸ relativeJetIdeal k N

abbrev relativeJetMk : Polynomial k →+* RelativeJetRing k N :=
  Ideal.Quotient.mk (relativeJetIdeal k N)

def relativeJetGround : k →+* RelativeJetRing k N :=
  (relativeJetMk k N).comp Polynomial.C

def relativeJetParameter : RelativeJetRing k N :=
  relativeJetMk k N Polynomial.X

theorem relativeJetParameter_pow_zero :
    relativeJetParameter k N ^ N = 0 := by
  rw [relativeJetParameter, ← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

theorem relativeJetParameter_pow_zero_of_ge (r : ℕ) (hr : N ≤ r) :
    relativeJetParameter k N ^ r = 0 := by
  have h : r = N + (r-N) := by omega
  conv_lhs =>
    rw [h]
  rw [pow_add, relativeJetParameter_pow_zero, zero_mul]

theorem relativeJetMk_monomial (r : ℕ) (a : k) :
    relativeJetMk k N (Polynomial.monomial r a) =
      relativeJetGround k N a * relativeJetParameter k N ^ r := by
  change relativeJetMk k N (Polynomial.monomial r a) =
    relativeJetMk k N (Polynomial.C a) * (relativeJetMk k N Polynomial.X) ^ r
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]

theorem relativeJetMk_monomial_high (r : ℕ) (a : k) (hr : N ≤ r) :
    relativeJetMk k N (Polynomial.monomial r a) = 0 := by
  rw [relativeJetMk_monomial, relativeJetParameter_pow_zero_of_ge k N r hr, mul_zero]

theorem relativeJetMk_monomial_mul (r s : ℕ) (a b : k) :
    relativeJetMk k N (Polynomial.monomial r a) *
      relativeJetMk k N (Polynomial.monomial s b) =
    relativeJetMk k N (Polynomial.monomial (r+s) (a*b)) := by
  simp only [relativeJetMk_monomial, map_mul, pow_add]
  ac_rfl

#print axioms relativeJetParameter_pow_zero
#print axioms relativeJetParameter_pow_zero_of_ge
#print axioms relativeJetMk_monomial
#print axioms relativeJetMk_monomial_high
#print axioms relativeJetMk_monomial_mul
end HigherReconstruction.Characteristic.DiagonalBar.Prism
