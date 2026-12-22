import D5ActualFirstWireMonicIncidence
import Mathlib.Tactic.Ring

/-! The second original incidence equation remains nonzero in each
one-equation affine chart. Specialize only V or U to 0 and Z to 1;
the difference between the two evaluations of the free variable is
literally 1. The affine geometry and remaining terms are not replaced. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5ActualAffine
universe u
variable (K : Type u) [Field K]

private def firstRegularCoeffVal : OldUParam → K
  | .v => 0
  | .z => 1
  | .root _ => 0

def firstRegularCoeff : OldUBase K →+* K :=
  MvPolynomial.eval₂Hom (RingHom.id K) (firstRegularCoeffVal K)

private theorem firstRegularCoeff_ratio : firstRegularCoeff K (oldUV K) = 0 :=
  MvPolynomial.eval₂Hom_X' _ _ _
private theorem firstRegularCoeff_Z : firstRegularCoeff K (oldUZ K) = 1 :=
  MvPolynomial.eval₂Hom_X' _ _ _

def firstRegularPoint (k : Bool) (b : OldUBase K) (x : K) : FirstUProduct K →+* K :=
  (Polynomial.eval₂RingHom (firstRegularCoeff K) x).comp (boolLinearIncidenceEval k (oldUV K) b)

private theorem firstRegularPoint_C (k : Bool) (b : OldUBase K) (x : K) (a : OldUBase K) :
    firstRegularPoint K k b x (MvPolynomial.C a) = firstRegularCoeff K a := by
  change Polynomial.eval₂RingHom (firstRegularCoeff K) x
      (boolLinearIncidenceEval k (oldUV K) b (MvPolynomial.C a)) = _
  exact (congrArg (Polynomial.eval₂RingHom (firstRegularCoeff K) x)
      (boolLinearIncidenceEval_C k (oldUV K) b a)).trans (Polynomial.eval₂_C _ _)

private theorem firstRegularPoint_free (k : Bool) (b : OldUBase K) (x : K) :
    firstRegularPoint K k b x (MvPolynomial.X k) = x := by
  change Polynomial.eval₂RingHom (firstRegularCoeff K) x
      (boolLinearIncidenceEval k (oldUV K) b (MvPolynomial.X k)) = _
  exact (congrArg (Polynomial.eval₂RingHom (firstRegularCoeff K) x)
      (boolLinearIncidenceEval_free k (oldUV K) b)).trans (Polynomial.eval₂_X _ _)

theorem firstUActual_second_at_specialized_point (x : K) :
    firstRegularPoint K false (firstUActualMonicOffset K) x (firstUProdWireC K) =
      x + firstRegularCoeff K (oldUP K) := by
  rw [firstUProdWireC, map_add, map_mul, firstRegularPoint_C, firstRegularCoeff_ratio,
    zero_mul, add_zero, firstUProdC, map_add, firstUProdX, firstRegularPoint_free,
    firstRegularPoint_C]

theorem firstVActual_second_at_specialized_point (x : K) :
    firstRegularPoint K true (firstVActualMonicOffset K) x (firstVProdWireD K) =
      (x + firstRegularCoeff K (oldUS K)) + firstRegularCoeff K (2 * oldUSigma K 5) := by
  rw [firstVProdWireD, map_add, map_mul, firstRegularPoint_C, firstRegularCoeff_ratio,
    zero_mul, zero_add, firstUProdD, map_add, map_mul, firstRegularPoint_C, firstRegularCoeff_Z,
    one_mul, map_add, firstUProdY, firstRegularPoint_free, firstRegularPoint_C, firstRegularPoint_C]

private theorem firstRegular_not_both_zero (a b : K) (h0 : a + b = 0)
    (h1 : (1 + a) + b = 0) : False := by
  have h : (1 : K) = 0 := by
    calc
      1 = ((1 + a) + b) - (a + b) := by ring
      _ = 0 := by rw [h0, h1, sub_zero]
  exact one_ne_zero h

theorem firstUActual_second_eval_ne_zero :
    boolLinearIncidenceEval false (oldUV K) (firstUActualMonicOffset K) (firstUProdWireC K) ≠ 0 := by
  intro h
  have hp (x : K) : firstRegularPoint K false (firstUActualMonicOffset K) x (firstUProdWireC K) = 0 :=
    (congrArg (Polynomial.eval₂RingHom (firstRegularCoeff K) x) h).trans (map_zero _)
  rw [firstUActual_second_at_specialized_point] at hp
  exact firstRegular_not_both_zero K (firstRegularCoeff K (oldUP K)) 0
    (by simpa only [zero_add, add_zero] using hp 0)
    (by simpa only [add_zero] using hp 1)

theorem firstVActual_second_eval_ne_zero :
    boolLinearIncidenceEval true (oldUV K) (firstVActualMonicOffset K) (firstVProdWireD K) ≠ 0 := by
  intro h
  have hp (x : K) : firstRegularPoint K true (firstVActualMonicOffset K) x (firstVProdWireD K) = 0 :=
    (congrArg (Polynomial.eval₂RingHom (firstRegularCoeff K) x) h).trans (map_zero _)
  rw [firstVActual_second_at_specialized_point] at hp
  exact firstRegular_not_both_zero K (firstRegularCoeff K (oldUS K))
    (firstRegularCoeff K (2 * oldUSigma K 5))
    (by simpa only [zero_add] using hp 0) (hp 1)

#print axioms firstUActual_second_at_specialized_point
#print axioms firstVActual_second_at_specialized_point
#print axioms firstUActual_second_eval_ne_zero
#print axioms firstVActual_second_eval_ne_zero
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
