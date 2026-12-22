import D5GeoActualCartanDeformationCoordinates
import D5GeoActualCartanUniversalEquation
import Mathlib.Tactic.FinCases

/-! These are the weights of the real coefficient map from Cartan.
In particular its first-order Cartan-axis coefficients vanish;
this is distinct from the coefficient-coordinate Kodaira–Spencer map. -/
open scoped BigOperators
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl
universe u v
variable {A : Type u} {B : Type v} [CommRing A] [CommRing B]

def actualD5DeformationWeight (j : Fin 5) : ℕ := ![2, 4, 6, 8, 5] j

set_option linter.unusedSimpArgs false in
theorem actualD5DeformationCoordinates_scale (s : A) (b : Vec A) (j : Fin 5) :
    actualD5DeformationCoordinates (fun i => s * b i) j =
      s ^ actualD5DeformationWeight j * actualD5DeformationCoordinates b j := by
  fin_cases j <;> simp [actualD5DeformationCoordinates, actualD5DeformationWeight,
    orbitProduct, Fin.prod_univ_succ]
  all_goals ring

set_option linter.unusedSimpArgs false in
theorem actualD5DeformationCoordinates_map (f : A →+* B) (b : Vec A) (j : Fin 5) :
    actualD5DeformationCoordinates (fun i => f (b i)) j = f (actualD5DeformationCoordinates b j) := by
  fin_cases j <;> simp [actualD5DeformationCoordinates]
  change (∏ i : Index, f (b i)) = f (∏ i : Index, b i)
  rw [map_prod]

def actualD5CartanVectorAxis (b : Vec A) : Vec (Polynomial A) :=
  fun i => Polynomial.C (b i) * Polynomial.X

theorem actualD5CartanVectorAxis_coordinates (b : Vec A) (j : Fin 5) :
    actualD5DeformationCoordinates (actualD5CartanVectorAxis b) j =
      Polynomial.C (actualD5DeformationCoordinates b j) * Polynomial.X ^ actualD5DeformationWeight j := by
  have h : actualD5CartanVectorAxis b = (fun i => Polynomial.X * Polynomial.C (b i)) := by
    funext i
    exact mul_comm _ _
  rw [h, actualD5DeformationCoordinates_scale, actualD5DeformationCoordinates_map, mul_comm]

set_option linter.unusedSimpArgs false in
theorem actualD5CartanVectorAxis_linear_coordinates_zero (b : Vec A) (j : Fin 5) :
    (actualD5DeformationCoordinates (actualD5CartanVectorAxis b) j).coeff 1 = 0 := by
  rw [actualD5CartanVectorAxis_coordinates, Polynomial.coeff_C_mul_X_pow]
  fin_cases j <;> simp [actualD5DeformationWeight]

#print axioms actualD5DeformationCoordinates_scale
#print axioms actualD5DeformationCoordinates_map
#print axioms actualD5CartanVectorAxis_coordinates
#print axioms actualD5CartanVectorAxis_linear_coordinates_zero
end HigherReconstruction.D5Contact.Formal.Geometry.Weyl
