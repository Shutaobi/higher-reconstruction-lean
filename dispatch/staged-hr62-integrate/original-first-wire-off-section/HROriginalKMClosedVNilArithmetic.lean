import HROriginalKMClosedVPolynomial
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Exact square-zero ideals in the five hypersurface fibre models.
The signed generators are chosen to agree on the first middle overlap
and differ by q⁻¹ on the second. The claimed identification with the
nilradical requires a separate proof that the displayed quotients are reduced. -/
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVPolynomial
universe u
variable {R : Type u} [CommRing R]

def closedVReducedEquation (r : Fin 5) (p q : R) : R :=
  match r.val with
  | 0 => p * (1-p^2*q^3)
  | 1 => p*q*(1-p*q^2)
  | 2 => p*q*(1-q)
  | 3 => p*q*(p-1)
  | _ => q*(1-p^2*q)

def closedVNilAnn (r : Fin 5) (p q : R) : R :=
  match r.val with
  | 0 => 1
  | 1 => p
  | 2 => -(p*q)
  | 3 => -q
  | _ => 1

theorem closedVPrincipal_factor (r : Fin 5) (p q : R) :
    closedVPrincipalEquation r p q = closedVReducedEquation r p q * closedVNilAnn r p q := by
  fin_cases r <;> simp only [closedVPrincipalEquation, closedVReducedEquation, closedVNilAnn] <;> ring

theorem closedVReduced_sq_dvd (r : Fin 5) (p q : R) :
    closedVPrincipalEquation r p q ∣ (closedVReducedEquation r p q) ^ 2 := by
  fin_cases r
  · refine ⟨p*(1-p^2*q^3), ?_⟩
    change (p*(1-p^2*q^3)) ^ 2 = (p*(1-p^2*q^3)) * (p*(1-p^2*q^3))
    exact pow_two _
  · refine ⟨q*(1-p*q^2), ?_⟩
    change (p*q*(1-p*q^2)) ^ 2 = p^2*q*(1-p*q^2) * (q*(1-p*q^2))
    ring
  · refine ⟨-(1-q), ?_⟩
    change (p*q*(1-q)) ^ 2 = p^2*q^2*(q-1) * (-(1-q))
    ring
  · refine ⟨-(p*(p-1)), ?_⟩
    change (p*q*(p-1)) ^ 2 = p*q^2*(1-p) * (-(p*(p-1)))
    ring
  · refine ⟨q*(1-p^2*q), ?_⟩
    change (q*(1-p^2*q)) ^ 2 = (q*(1-p^2*q)) * (q*(1-p^2*q))
    exact pow_two _

theorem closedVNilGenerator_sq_zero (r : Fin 5) (p q : R) :
    (Ideal.Quotient.mk (Ideal.span {closedVPrincipalEquation r p q})
      (closedVReducedEquation r p q)) ^ 2 = 0 := by
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_span_singleton.mpr (closedVReduced_sq_dvd r p q)

theorem closedVReduced_mem_ann_iff [IsDomain R] (r : Fin 5) (p q x : R)
    (hn : closedVReducedEquation r p q ≠ 0) :
    Ideal.Quotient.mk (Ideal.span {closedVPrincipalEquation r p q})
        (closedVReducedEquation r p q) *
      Ideal.Quotient.mk (Ideal.span {closedVPrincipalEquation r p q}) x = 0 ↔
      closedVNilAnn r p q ∣ x := by
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, closedVPrincipal_factor]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, mul_left_cancel₀ hn (hy.trans (mul_assoc _ _ _))⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, by rw [hy, mul_assoc]⟩

#print axioms closedVPrincipal_factor
#print axioms closedVReduced_sq_dvd
#print axioms closedVNilGenerator_sq_zero
#print axioms closedVReduced_mem_ann_iff
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVPolynomial
