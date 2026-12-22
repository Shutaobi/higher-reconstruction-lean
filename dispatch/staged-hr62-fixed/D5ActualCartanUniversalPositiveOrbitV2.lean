import D5ActualCartanUniversalPointCoordinates
import D5ActualCartanPolynomialDilation

/-! The positive one-parameter orbit of a point of the exact original
Cartan quotient. The ring map exists before choosing a nonzero
parameter and retains the literal selected coordinate functions. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl
universe u v
variable {K : Type u} [Field K] {A : Type v} [CommRing A]
variable (f : ActualCartanUniversalRing K →+* A)

private def actualCartanOrbitConstantPoint : ActualCartanUniversalRing K →+* Polynomial A :=
  (Polynomial.C : A →+* Polynomial A).comp f

private theorem actualCartanUniversalPositiveOrbit_relation :
    MvPolynomial.eval (fun j => Polynomial.X ^ actualD5CartanFibreWeight j *
        actualCartanUniversalPointFibre (actualCartanOrbitConstantPoint f) j)
      (ActualCartanPolynomialOver (fun j => Polynomial.X *
        actualCartanUniversalPointRoots (actualCartanOrbitConstantPoint f) j)) = 0 := by
  rw [actualD5CartanPolynomial_eval_dilation, actualCartanUniversalPoint_coordinates_zero, mul_zero]

def actualCartanUniversalPositiveOrbit : ActualCartanUniversalRing K →+* Polynomial A :=
  let q := actualCartanOrbitConstantPoint f
  actualCartanUniversalPointOfCoordinates (actualCartanUniversalPointGround q)
    (fun j => Polynomial.X * actualCartanUniversalPointRoots q j)
    (fun j => Polynomial.X ^ actualD5CartanFibreWeight j * actualCartanUniversalPointFibre q j)
    (actualCartanUniversalPositiveOrbit_relation f)

private theorem actualCartanUniversalPositiveOrbit_mk
    (a : MvPolynomial (Fin 3) (ActualCartanParameterRing K)) :
    actualCartanUniversalPositiveOrbit f (Ideal.Quotient.mk (ActualCartanUniversalIdeal K) a) =
      actualCartanUniversalCoordinateEval (actualCartanUniversalPointGround (actualCartanOrbitConstantPoint f))
        (fun j => Polynomial.X * actualCartanUniversalPointRoots (actualCartanOrbitConstantPoint f) j)
        (fun j => Polynomial.X ^ actualD5CartanFibreWeight j *
          actualCartanUniversalPointFibre (actualCartanOrbitConstantPoint f) j) a :=
  actualCartanUniversalPointOfCoordinates_mk _ _ _ (actualCartanUniversalPositiveOrbit_relation f) a

theorem actualCartanUniversalPositiveOrbit_read_root (j : Index) :
    actualCartanUniversalPositiveOrbit f (actualCartanUniversalScalar (actualCartanUniversalRoot K j)) =
      Polynomial.X * Polynomial.C (actualCartanUniversalPointRoots f j) := by
  change actualCartanUniversalPositiveOrbit f (Ideal.Quotient.mk (ActualCartanUniversalIdeal K)
    (MvPolynomial.C (actualCartanUniversalRoot K j))) = _
  rw [actualCartanUniversalPositiveOrbit_mk, actualCartanUniversalCoordinateEval, MvPolynomial.eval₂Hom_C]
  exact MvPolynomial.eval₂Hom_X' _ _ j

theorem actualCartanUniversalPositiveOrbit_read_fibre (j : Fin 3) :
    actualCartanUniversalPositiveOrbit f (Ideal.Quotient.mk (ActualCartanUniversalIdeal K) (MvPolynomial.X j)) =
      Polynomial.X ^ actualD5CartanFibreWeight j * Polynomial.C (actualCartanUniversalPointFibre f j) :=
  (actualCartanUniversalPositiveOrbit_mk f _).trans (MvPolynomial.eval₂Hom_X' _ _ j)

theorem actualCartanUniversalPositiveOrbit_read_ground (a : K) :
    actualCartanUniversalPositiveOrbit f (actualCartanUniversalScalar (MvPolynomial.C a)) =
      Polynomial.C (actualCartanUniversalPointGround f a) := by
  change actualCartanUniversalPositiveOrbit f (Ideal.Quotient.mk (ActualCartanUniversalIdeal K)
    (MvPolynomial.C (MvPolynomial.C a))) = _
  rw [actualCartanUniversalPositiveOrbit_mk, actualCartanUniversalCoordinateEval, MvPolynomial.eval₂Hom_C]
  exact MvPolynomial.eval₂Hom_C _ _ a

#print axioms actualCartanUniversalPositiveOrbit_read_root
#print axioms actualCartanUniversalPositiveOrbit_read_fibre
#print axioms actualCartanUniversalPositiveOrbit_read_ground
end HigherReconstruction.D5Contact.Formal.Geometry.Weyl
end
