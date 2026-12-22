import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! Arithmetic of the five closed residual equations after setting
the original Weyl roots to zero and writing v=pq. Do not replace these
principal ideals by their radicals. Their identification with the
actual original fibre is a separate geometric proof. -/
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVPolynomial
universe u
variable {R : Type u} [CommRing R]

private theorem span_pair_eq_left {a b k : R} (hb : b = k * a) :
    Ideal.span ({a,b} : Set R) = Ideal.span {a} := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | h
    · exact Ideal.subset_span (Set.mem_singleton _)
    · rw [Set.mem_singleton_iff.mp h, hb]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
  · apply Ideal.span_le.mpr
    intro x h
    rw [Set.mem_singleton_iff.mp h]
    exact Ideal.subset_span (Set.mem_insert _ _)

def closedVDoubleEquationIdeal (r : Fin 5) (p q : R) : Ideal R :=
  Ideal.span ({q * (p*q)^(4-r.val) - (p*q)^2, p * (p*q)^r.val - (p*q)^3} : Set R)

def closedVPrincipalEquation (r : Fin 5) (p q : R) : R :=
  match r.val with
  | 0 => p * (1 - p^2*q^3)
  | 1 => p^2*q * (1-p*q^2)
  | 2 => p^2*q^2 * (q-1)
  | 3 => p*q^2 * (1-p)
  | _ => q * (1-p^2*q)

theorem closedVDoubleEquationIdeal_eq_principal (r : Fin 5) (p q : R) :
    closedVDoubleEquationIdeal r p q = Ideal.span {closedVPrincipalEquation r p q} := by
  fin_cases r
  · change Ideal.span ({q*(p*q)^4-(p*q)^2, p*(p*q)^0-(p*q)^3} : Set R) =
      Ideal.span {p*(1-p^2*q^3)}
    rw [Set.pair_comm, span_pair_eq_left (show q*(p*q)^4-(p*q)^2 =
      (-p*q^2)*(p*(p*q)^0-(p*q)^3) by ring)]
    rw [show p*(p*q)^0-(p*q)^3 = p*(1-p^2*q^3) by ring]
  · change Ideal.span ({q*(p*q)^3-(p*q)^2, p*(p*q)^1-(p*q)^3} : Set R) =
      Ideal.span {p^2*q*(1-p*q^2)}
    rw [Set.pair_comm, span_pair_eq_left (show q*(p*q)^3-(p*q)^2 =
      (-q)*(p*(p*q)^1-(p*q)^3) by ring)]
    rw [show p*(p*q)^1-(p*q)^3 = p^2*q*(1-p*q^2) by ring]
  · change Ideal.span ({q*(p*q)^2-(p*q)^2, p*(p*q)^2-(p*q)^3} : Set R) =
      Ideal.span {p^2*q^2*(q-1)}
    rw [span_pair_eq_left (show p*(p*q)^2-(p*q)^3 =
      (-p)*(q*(p*q)^2-(p*q)^2) by ring)]
    rw [show q*(p*q)^2-(p*q)^2 = p^2*q^2*(q-1) by ring]
  · change Ideal.span ({q*(p*q)^1-(p*q)^2, p*(p*q)^3-(p*q)^3} : Set R) =
      Ideal.span {p*q^2*(1-p)}
    rw [span_pair_eq_left (show p*(p*q)^3-(p*q)^3 =
      (-p^2*q)*(q*(p*q)^1-(p*q)^2) by ring)]
    rw [show q*(p*q)^1-(p*q)^2 = p*q^2*(1-p) by ring]
  · change Ideal.span ({q*(p*q)^0-(p*q)^2, p*(p*q)^4-(p*q)^3} : Set R) =
      Ideal.span {q*(1-p^2*q)}
    rw [span_pair_eq_left (show p*(p*q)^4-(p*q)^3 =
      (-p^3*q^2)*(q*(p*q)^0-(p*q)^2) by ring)]
    rw [show q*(p*q)^0-(p*q)^2 = q*(1-p^2*q) by ring]

#print axioms closedVDoubleEquationIdeal_eq_principal
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVPolynomial
