import D5GeoKMAdjacent23ResidualOverlap

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap
universe u

/-- A₅ has empty tail: q₅ is literally y′. These are the actual relative
A₄ equations under p₄ ↦ ℓ₄p₅, q₄ ↦ p₅⁻¹. -/
theorem lastPivot_forward_relators {B : Type u} [CommRing B]
    (x y m l h p pi : B) (hu : p * pi = 1)
    (hpy : p * y = h) (hx : x + (m * l) * p = 0) :
    (l * p) * pi = l ∧ y = pi * h ∧ x + m * (l * p) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_assoc, hu, mul_one]
  · calc
      y = (p * pi) * y := by rw [hu, one_mul]
      _ = pi * (p * y) := by ring
      _ = pi * h := by rw [hpy]
  · simpa only [mul_assoc] using hx

/-- The reverse substitutions hold without inverting any Cartan factor. -/
theorem lastPivot_reverse_relators {B : Type u} [CommRing B]
    (x y m l h p q qi : B) (hu : q * qi = 1)
    (hpq : p * q = l) (hy : y = q * h) (hx : x + m * p = 0) :
    qi * y = h ∧ x + (m * l) * qi = 0 := by
  have hl : l * qi = p := by rw [← hpq, mul_assoc, hu, mul_one]
  refine ⟨?_, ?_⟩
  · calc
      qi * y = qi * (q * h) := by rw [hy]
      _ = (q * qi) * h := by ring
      _ = h := by rw [hu, one_mul]
  · simpa only [mul_assoc, hl] using hx

section Actual
variable {K : Type u} [Field K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

def fifthPivotIdeal : Ideal (Polynomial (VChart c i)) :=
  Ideal.span ({Polynomial.X * Polynomial.C (headYPrime c i) -
    Polynomial.C (headFactor c i 4),
    Polynomial.C (headXPrime c i) +
      Polynomial.C ((((2 * headFactor c i 0) * headFactor c i 1) *
        headFactor c i 2) * headFactor c i 3) * Polynomial.X} :
    Set (Polynomial (VChart c i)))

abbrev FifthPivot := Polynomial (VChart c i) ⧸ fifthPivotIdeal c i

def fifthPivotP : FifthPivot c i :=
  Ideal.Quotient.mk (fifthPivotIdeal c i) Polynomial.X

abbrev FifthPreviousOpen := Localization.Away (fifthPivotP c i)
end Actual

#print axioms lastPivot_forward_relators
#print axioms lastPivot_reverse_relators

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap
end
