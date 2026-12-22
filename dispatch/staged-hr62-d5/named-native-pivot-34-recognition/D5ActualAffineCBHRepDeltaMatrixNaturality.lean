import D5ActualAffineCBHRepDeltaMoment

/-! Entries, projector blocks and all six signed moment expressions
commute with actual coefficient homomorphisms. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation.UniversalDelta
open DeltaMatrices (Mat E)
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
  rcases v with _ | v
  · simp only [momentForm, map_mul]
  · fin_cases v <;> simp [momentForm]

#print axioms map_E
#print axioms map_matrix_smul
#print axioms map_momentForm
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation.UniversalDelta
