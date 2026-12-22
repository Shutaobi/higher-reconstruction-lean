import D5GeoActualCartanDeformationPolynomial
import D5GeoActualCartanCentralTjurinaCoeff

/-! Vary the actual five coefficient coordinates along T·v.
The polynomial over the same central ambient has its literal
constant and first coefficients, before taking the Tjurina quotient. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl.CentralTjurina
universe u
variable (K : Type u) [Field K]

def signedDirections (v : Fin 5 → K) : Fin 5 → K :=
  ![v 3, -v 2, v 1, -v 0, 2 * v 4]

def deformationAxis (v : Fin 5 → K) : Polynomial (Raw K) :=
  MvPolynomial.eval₂Hom (Polynomial.mapRingHom (MvPolynomial.C : K →+* Raw K))
    (fun j => Polynomial.C (MvPolynomial.X j))
    (actualD5DeformationPolynomial (fun j => Polynomial.C (v j) * Polynomial.X))

theorem actualD5_deformationAxis_formula (v : Fin 5 → K) :
    deformationAxis K v =
      Polynomial.C (ActualCartanFibrePolynomial (0 : Vec K)) +
      Polynomial.C (linearNormal K (signedDirections K v)) * Polynomial.X := by
  simp [deformationAxis, actualD5DeformationPolynomial, actualD5Central_polynomial,
    linearNormal, signedDirections]
  simp only [map_ofNat]
  ring

theorem actualD5_deformationAxis_constant (v : Fin 5 → K) :
    (deformationAxis K v).coeff 0 = ActualCartanFibrePolynomial (0 : Vec K) := by
  rw [actualD5_deformationAxis_formula]
  simp

theorem actualD5_deformationAxis_linear (v : Fin 5 → K) :
    (deformationAxis K v).coeff 1 = linearNormal K (signedDirections K v) := by
  rw [actualD5_deformationAxis_formula]
  simp

#print axioms actualD5_deformationAxis_formula
#print axioms actualD5_deformationAxis_constant
#print axioms actualD5_deformationAxis_linear
end HigherReconstruction.D5Contact.Formal.Geometry.Weyl.CentralTjurina
