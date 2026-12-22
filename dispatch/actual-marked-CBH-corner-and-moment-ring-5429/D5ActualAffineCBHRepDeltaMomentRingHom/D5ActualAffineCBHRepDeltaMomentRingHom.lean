import D5ActualAffineCBHRepDeltaMoment

/-! The moment expressions are noncommutative ring polynomials, and
their exact map formula holds for arbitrary matrix ring homomorphisms,
not just coefficient maps. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation.UniversalDelta
open DeltaMatrices (Mat)
open Edge

universe u v
variable {R : Type u} [CommRing R] {S : Type v} [CommRing S]

theorem momentForm_ringHom (m : Mat R →+* Mat S) (x : Arrow → Mat R) (v : Option V) :
    m (momentForm x v) = momentForm (fun a => m (x a)) v := by
  rcases v with _ | v
  · exact m.map_mul _ _
  · fin_cases v
    · exact m.map_mul _ _
    · change m (x (.finite u₂) * x (.finite v₂) - x (.finite v₁) * x (.finite u₁) -
        x .back * x .out) =
          m (x (.finite u₂)) * m (x (.finite v₂)) - m (x (.finite v₁)) * m (x (.finite u₁)) -
            m (x .back) * m (x .out)
      simp only [map_sub, map_mul]
    · change m (x (.finite Edge.plus) * x (.finite qplus) +
        x (.finite Edge.minus) * x (.finite qminus) - x (.finite v₂) * x (.finite u₂)) =
          m (x (.finite Edge.plus)) * m (x (.finite qplus)) +
            m (x (.finite Edge.minus)) * m (x (.finite qminus)) - m (x (.finite v₂)) * m (x (.finite u₂))
      simp only [map_sub, map_add, map_mul]
    · change m (-(x (.finite qplus) * x (.finite Edge.plus))) =
        -(m (x (.finite qplus)) * m (x (.finite Edge.plus)))
      simp only [map_neg, map_mul]
    · change m (-(x (.finite qminus) * x (.finite Edge.minus))) =
        -(m (x (.finite qminus)) * m (x (.finite Edge.minus)))
      simp only [map_neg, map_mul]

#print axioms momentForm_ringHom
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation.UniversalDelta
