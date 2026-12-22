import HigherReconstruction.D5GeoCartan
import Mathlib.Tactic.Ring

/-! Literal coefficients of the original D5 family. The coordinate
tuple is (e₁(b²), e₂(b²), e₃(b²), e₄(b²), P(b)). It is not the
Cartan vector b and does not assume analytic deformation theory. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl
universe u
variable {A : Type u} [CommRing A]

def actualD5DeformationCoordinates (b : Vec A) : Fin 5 → A :=
  ![b 0 ^ 2 +
      b 1 ^ 2 +
      b 2 ^ 2 +
      b 3 ^ 2 +
      b 4 ^ 2,
    b 0 ^ 2 * b 1 ^ 2 +
      b 0 ^ 2 * b 2 ^ 2 +
      b 0 ^ 2 * b 3 ^ 2 +
      b 0 ^ 2 * b 4 ^ 2 +
      b 1 ^ 2 * b 2 ^ 2 +
      b 1 ^ 2 * b 3 ^ 2 +
      b 1 ^ 2 * b 4 ^ 2 +
      b 2 ^ 2 * b 3 ^ 2 +
      b 2 ^ 2 * b 4 ^ 2 +
      b 3 ^ 2 * b 4 ^ 2,
    b 0 ^ 2 * b 1 ^ 2 * b 2 ^ 2 +
      b 0 ^ 2 * b 1 ^ 2 * b 3 ^ 2 +
      b 0 ^ 2 * b 1 ^ 2 * b 4 ^ 2 +
      b 0 ^ 2 * b 2 ^ 2 * b 3 ^ 2 +
      b 0 ^ 2 * b 2 ^ 2 * b 4 ^ 2 +
      b 0 ^ 2 * b 3 ^ 2 * b 4 ^ 2 +
      b 1 ^ 2 * b 2 ^ 2 * b 3 ^ 2 +
      b 1 ^ 2 * b 2 ^ 2 * b 4 ^ 2 +
      b 1 ^ 2 * b 3 ^ 2 * b 4 ^ 2 +
      b 2 ^ 2 * b 3 ^ 2 * b 4 ^ 2,
    b 0 ^ 2 * b 1 ^ 2 * b 2 ^ 2 * b 3 ^ 2 +
      b 0 ^ 2 * b 1 ^ 2 * b 2 ^ 2 * b 4 ^ 2 +
      b 0 ^ 2 * b 1 ^ 2 * b 3 ^ 2 * b 4 ^ 2 +
      b 0 ^ 2 * b 2 ^ 2 * b 3 ^ 2 * b 4 ^ 2 +
      b 1 ^ 2 * b 2 ^ 2 * b 3 ^ 2 * b 4 ^ 2, orbitProduct b]

theorem actualD5_familyF_deformationCoordinates (b : Vec A) :
    familyF b = Polynomial.X ^ 5 +
      Polynomial.C (-actualD5DeformationCoordinates b 0) * Polynomial.X ^ 4 +
      Polynomial.C (actualD5DeformationCoordinates b 1) * Polynomial.X ^ 3 +
      Polynomial.C (-actualD5DeformationCoordinates b 2) * Polynomial.X ^ 2 +
      Polynomial.C (actualD5DeformationCoordinates b 3) * Polynomial.X +
      Polynomial.C (-(actualD5DeformationCoordinates b 4)^2) := by
  simp [familyF, actualD5DeformationCoordinates, orbitProduct, Fin.prod_univ_succ]
  ring

theorem actualD5_familyG_deformationCoordinates (b : Vec A) :
    familyG b = Polynomial.X ^ 4 +
      Polynomial.C (-actualD5DeformationCoordinates b 0) * Polynomial.X ^ 3 +
      Polynomial.C (actualD5DeformationCoordinates b 1) * Polynomial.X ^ 2 +
      Polynomial.C (-actualD5DeformationCoordinates b 2) * Polynomial.X +
      Polynomial.C (actualD5DeformationCoordinates b 3) := by
  have hX : (Polynomial.X : Polynomial A).divX = 1 := by
    simpa using (Polynomial.divX_X_pow (R := A) (n := 1))
  rw [familyG, actualD5_familyF_deformationCoordinates]
  simp only [Polynomial.divX_add, Polynomial.divX_C_mul, Polynomial.divX_C, Polynomial.divX_X_pow, hX]
  norm_num

#print axioms actualD5_familyF_deformationCoordinates
#print axioms actualD5_familyG_deformationCoordinates
end HigherReconstruction.D5Contact.Formal.Geometry.Weyl
