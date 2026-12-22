import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Tactic.Ring

/-! Clear one common nonzero coefficient denominator in a polynomial
over a fraction field. This is the literal coefficient localization
for the horizontal primes in the bivariate dimension calculation. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Height
open Polynomial
universe u
variable (A : Type u) [CommRing A] [IsDomain A]

abbrev actualFibrePolynomialFractionMap : Polynomial A →+* Polynomial (FractionRing A) :=
  Polynomial.mapRingHom (algebraMap A (FractionRing A))

omit [IsDomain A] in
theorem actualFibrePolynomialFractionMap_C (x : A) :
    actualFibrePolynomialFractionMap A (C x) = C (algebraMap A (FractionRing A) x) :=
  Polynomial.map_C _

omit [IsDomain A] in
theorem actualFibrePolynomialFractionMap_injective :
    Function.Injective (actualFibrePolynomialFractionMap A) :=
  Polynomial.map_injective _ (IsFractionRing.injective A (FractionRing A))

omit [IsDomain A] in
theorem actualFibrePolynomialFraction_clearDenominator (p : Polynomial (FractionRing A)) :
    ∃ (x : Polynomial A) (s : nonZeroDivisors A),
      p * C (algebraMap A (FractionRing A) s) = actualFibrePolynomialFractionMap A x := by
  let f := actualFibrePolynomialFractionMap A
  let a := algebraMap A (FractionRing A)
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      obtain ⟨x,s,hx⟩ := hp
      obtain ⟨y,t,hy⟩ := hq
      refine ⟨x * C (t : A) + y * C (s : A), s * t, ?_⟩
      change (p + q) * C (a ((s : A) * (t : A))) = f (x * C (t : A) + y * C (s : A))
      calc
        _ = (p * C (a s)) * C (a t) + (q * C (a t)) * C (a s) := by
          rw [a.map_mul, C.map_mul]
          ring
        _ = f x * C (a t) + f y * C (a s) := by rw [hx, hy]
        _ = _ := by
          have cs : f (C (s : A)) = C (a s) := actualFibrePolynomialFractionMap_C A s
          have ct : f (C (t : A)) = C (a t) := actualFibrePolynomialFractionMap_C A t
          rw [map_add, map_mul, map_mul, cs, ct]
  | monomial n b =>
      obtain ⟨⟨x,s⟩,hx⟩ := IsLocalization.surj (nonZeroDivisors A) b
      refine ⟨monomial n x,s,?_⟩
      change monomial n b * C (a s) = (monomial n x).map a
      rw [monomial_mul_C, hx, map_monomial]

#print axioms actualFibrePolynomialFractionMap_C
#print axioms actualFibrePolynomialFractionMap_injective
#print axioms actualFibrePolynomialFraction_clearDenominator
end HigherReconstruction.D5Contact.Formal.Geometry.Height
end
