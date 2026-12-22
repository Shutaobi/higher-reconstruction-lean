import D5ActualAffineCBHRepDeltaMoment

/-! Entries, projector blocks and all six signed moment expressions
commute with actual coefficient homomorphisms. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation.UniversalDelta
open DeltaMatrices (Mat E)
open Edge
universe u v
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] (f : R →+* S)

theorem map_E (v : Option V) : f.mapMatrix (E R v) = E S v := by
  rw [E_eq_blockDiagonal, E_eq_blockDiagonal]
  change (Matrix.diagonal (fun i => if rowVertex i = v then (1 : R) else 0)).map f = _
  rw [Matrix.diagonal_map f.map_zero]
  apply congrArg (Matrix.diagonal : (Fin 8 → S) → Mat S)
  funext i
  by_cases h : rowVertex i = v <;> simp [h]

theorem map_matrix_smul (a : R) (M : Mat R) :
    f.mapMatrix (a • M) = f a • f.mapMatrix M := by
  apply Matrix.ext
  intro i j
  change f (a * M i j) = f a * f (M i j)
  exact map_mul f _ _

theorem map_momentForm (x : Arrow → Mat R) (v : Option V) :
    f.mapMatrix (momentForm x v) = momentForm (fun a => f.mapMatrix (x a)) v := by
  let m : Mat R →+* Mat S := f.mapMatrix
  change m (momentForm x v) = momentForm (fun a => m (x a)) v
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

#print axioms map_E
#print axioms map_matrix_smul
#print axioms map_momentForm
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation.UniversalDelta
