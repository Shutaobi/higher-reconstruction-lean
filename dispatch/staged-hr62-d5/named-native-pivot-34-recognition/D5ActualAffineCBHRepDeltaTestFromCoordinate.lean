import D5ActualAffineCBHRepDeltaPointRead

/-! A coordinate homomorphism gives the literal signed test point;
the exact coordinate quotient is determined by those arrow reads. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation.UniversalDelta
open DeltaMatrices (Mat)

universe u v
variable {R : Type u} [CommRing R] {lam : Option V → R}
variable {S : Type v} [CommRing S] [Algebra R S]

def testPointFromCoordinate (f : CoordinateRing lam →ₐ[R] S) : TestPoint lam S where
  arrow a := f.toRingHom.mapMatrix (coordinateArrow lam a)
  block a := by
    have h := coordinateArrow_block lam a
    constructor
    · simpa only [map_mul, map_E] using
        congrArg (f.toRingHom.mapMatrix : Mat (CoordinateRing lam) →+* Mat S) h.1
    · simpa only [map_mul, map_E] using
        congrArg (f.toRingHom.mapMatrix : Mat (CoordinateRing lam) →+* Mat S) h.2
  moment j := by
    have h := congrArg (f.toRingHom.mapMatrix : Mat (CoordinateRing lam) →+* Mat S)
      (coordinateMoment lam j)
    have hc : f.toRingHom (algebraMap R (CoordinateRing lam) (lam j)) = algebraMap R S (lam j) :=
      f.commutes (lam j)
    rw [map_momentForm, map_matrix_smul, map_E, hc] at h
    exact h

theorem pointRead_fromCoordinate (f : CoordinateRing lam →ₐ[R] S) :
    pointRead (testPointFromCoordinate f) = f :=
  (pointRead_unique (testPointFromCoordinate f) f (fun _ => rfl)).symm

theorem coordinateHom_ext_on_actual_arrows {f g : CoordinateRing lam →ₐ[R] S}
    (h : ∀ a, f.toRingHom.mapMatrix (coordinateArrow lam a) =
      g.toRingHom.mapMatrix (coordinateArrow lam a)) : f = g :=
  (pointRead_fromCoordinate f).symm.trans
    (pointRead_unique (testPointFromCoordinate f) g (fun a => (h a).symm)).symm

#print axioms testPointFromCoordinate
#print axioms pointRead_fromCoordinate
#print axioms coordinateHom_ext_on_actual_arrows
end UniversalDelta
