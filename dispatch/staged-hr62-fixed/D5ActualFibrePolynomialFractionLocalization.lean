import D5ActualFibrePolynomialFractionClearing

/-! The literal map of polynomial rings to the coefficient
fraction field is the localization at nonzero coefficient
constants, not a localization at all nonzero polynomials. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Height
open Polynomial
universe u
variable (A : Type u) [CommRing A] [IsDomain A]

def actualFibrePolynomialFractionDenominators : Submonoid (Polynomial A) :=
  (nonZeroDivisors A).map (C : A →+* Polynomial A)

theorem actualFibrePolynomialFraction_isLocalization :
    letI : Algebra (Polynomial A) (Polynomial (FractionRing A)) :=
      (actualFibrePolynomialFractionMap A).toAlgebra
    IsLocalization (actualFibrePolynomialFractionDenominators A) (Polynomial (FractionRing A)) := by
  letI : Algebra (Polynomial A) (Polynomial (FractionRing A)) :=
    (actualFibrePolynomialFractionMap A).toAlgebra
  refine { map_units := ?_, surj := ?_, exists_of_eq := ?_ }
  · intro d
    obtain ⟨x, hx, hxd⟩ := d.property
    let t : nonZeroDivisors A := ⟨x,hx⟩
    change IsUnit (actualFibrePolynomialFractionMap A (d : Polynomial A))
    rw [← hxd, actualFibrePolynomialFractionMap_C]
    exact (IsLocalization.map_units (FractionRing A) t).map
      (C : FractionRing A →+* Polynomial (FractionRing A))
  · intro z
    obtain ⟨x,s,hs⟩ := actualFibrePolynomialFraction_clearDenominator A z
    let d : actualFibrePolynomialFractionDenominators A := ⟨C (s : A),⟨s,s.property,rfl⟩⟩
    refine ⟨⟨x,d⟩,?_⟩
    change z * actualFibrePolynomialFractionMap A (C (s : A)) =
      actualFibrePolynomialFractionMap A x
    rw [actualFibrePolynomialFractionMap_C]
    exact hs
  · intro x y eq
    have hxy : x = y := actualFibrePolynomialFractionMap_injective A eq
    exact ⟨1, congrArg (fun z : Polynomial A => 1 * z) hxy⟩

#print axioms actualFibrePolynomialFraction_isLocalization
end HigherReconstruction.D5Contact.Formal.Geometry.Height
end
