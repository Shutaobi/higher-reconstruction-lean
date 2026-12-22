import D5GeoActualCartanDeformationPolynomial
import D5GeoActualCartanDeformationWeights
import Mathlib.Tactic.Ring

/-! Positive weights on the genuine Cartan-family coordinates.
The two outer affine moment variables are not involved: this is the
actual surface equation after the verified Wire-coordinate change. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl
universe u
variable {A : Type u} [CommRing A]

def actualD5CartanFibreWeight (j : Fin 3) : ℕ := ![4, 2, 3] j

theorem actualD5DeformationPolynomial_eval_dilation (s : A) (b : Vec A) (x : Fin 3 → A) :
    MvPolynomial.eval (fun j => s ^ actualD5CartanFibreWeight j * x j)
      (actualD5DeformationPolynomial (actualD5DeformationCoordinates (fun k => s * b k))) =
    s ^ 8 * MvPolynomial.eval x (actualD5DeformationPolynomial (actualD5DeformationCoordinates b)) := by
  simp [actualD5DeformationPolynomial, actualD5DeformationCoordinates_scale, actualD5CartanFibreWeight,
    actualD5DeformationWeight]
  ring

theorem actualD5CartanPolynomial_eval_dilation (s : A) (b : Vec A) (x : Fin 3 → A) :
    MvPolynomial.eval (fun j => s ^ actualD5CartanFibreWeight j * x j)
      (ActualCartanPolynomialOver (fun k => s * b k)) =
    s ^ 8 * MvPolynomial.eval x (ActualCartanPolynomialOver b) := by
  simpa only [actualD5DeformationPolynomial_specializes] using
    actualD5DeformationPolynomial_eval_dilation s b x

#print axioms actualD5DeformationPolynomial_eval_dilation
#print axioms actualD5CartanPolynomial_eval_dilation
end HigherReconstruction.D5Contact.Formal.Geometry.Weyl
end
