import D5ActualAffineCBHRepDeltaQuotient
import D5ActualAffineCBHRepDeltaMatrixNaturality

/-! Canonical matrices in the actual fixed-projector representation
ring. Their readback is a polynomial coordinate in every allowed
slot; all six signed equations hold at once. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation.UniversalDelta
open DeltaMatrices (Mat E)
universe u
variable {R : Type u} [CommRing R] (lam : Option V → R)

def coordinateArrow (a : Arrow) : Mat (CoordinateRing lam) :=
  (quotientRead lam).toRingHom.mapMatrix (rawArrow R a)

theorem coordinateArrow_valid (a : Arrow) (i j : Fin 8) (h : SlotCondition a i j) :
    coordinateArrow lam a i j = quotientRead lam (MvPolynomial.X ⟨(a, i, j), h⟩) := by
  change quotientRead lam (rawArrow R a i j) = _
  rw [rawArrow_entry_of_valid R a i j h]

theorem coordinateArrow_invalid (a : Arrow) (i j : Fin 8) (h : ¬SlotCondition a i j) :
    coordinateArrow lam a i j = 0 := by
  change quotientRead lam (rawArrow R a i j) = _
  rw [rawArrow_entry_of_invalid R a i j h, map_zero]

theorem coordinateArrow_block (a : Arrow) :
    Block a.sourceVertex a.targetVertex (coordinateArrow lam a) := by
  have h₁ := congrArg ((quotientRead lam).toRingHom.mapMatrix : Mat (Polynomial R) →+*
      Mat (CoordinateRing lam)) (rawArrow_source R a)
  have h₂ := congrArg ((quotientRead lam).toRingHom.mapMatrix : Mat (Polynomial R) →+*
      Mat (CoordinateRing lam)) (rawArrow_target R a)
  constructor
  · simpa only [map_mul, map_E, coordinateArrow] using h₁
  · simpa only [map_mul, map_E, coordinateArrow] using h₂

theorem coordinateMoment (v : Option V) :
    momentForm (coordinateArrow lam) v = algebraMap R (CoordinateRing lam) (lam v) • E (CoordinateRing lam) v := by
  let f := (quotientRead lam).toRingHom
  have h : f.mapMatrix (rawMoment lam v) = 0 :=
    Matrix.ext (fun i j => quotientRead_moment_entry lam v i j)
  rw [rawMoment, map_sub, map_momentForm, map_matrix_smul, map_E] at h
  change momentForm (coordinateArrow lam) v -
    quotientRead lam (MvPolynomial.C (lam v)) • E (CoordinateRing lam) v = 0 at h
  have hc : quotientRead lam (MvPolynomial.C (lam v)) = algebraMap R (CoordinateRing lam) (lam v) :=
    (quotientRead lam).commutes (lam v)
  rw [hc] at h
  exact sub_eq_zero.mp h

#print axioms coordinateArrow_valid
#print axioms coordinateArrow_invalid
#print axioms coordinateArrow_block
#print axioms coordinateMoment
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation.UniversalDelta
