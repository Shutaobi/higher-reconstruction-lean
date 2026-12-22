import D5GeoActualCartanFibrePolynomial
import Mathlib.Algebra.Polynomial.Derivative

/-! The actual central polynomial and its three formal partials.
An axis is translated by a variable over the polynomial ambient,
so these are polynomial identities, not tests at scalar points. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl.CentralTjurina
universe u
variable (K : Type u) [Field K]

abbrev Raw := MvPolynomial (Fin 3) K

abbrev X : Raw K := MvPolynomial.X 0
abbrev Y : Raw K := MvPolynomial.X 1
abbrev Z : Raw K := MvPolynomial.X 2

theorem actualD5Central_familyG :
    familyG (0 : Vec K) = (Polynomial.X : Polynomial K)^4 := by
  have hf : familyF (0 : Vec K) = (Polynomial.X : Polynomial K)^5 := by
    calc
      _ = ∏ _ : Fin 5, (Polynomial.X : Polynomial K) := by simp [familyF]
      _ = _ := by simp
  rw [familyG, hf]
  ext n
  simp only [Polynomial.coeff_divX, Polynomial.coeff_X_pow]
  by_cases hn : n = 4
  · simp only [if_pos (by omega : n + 1 = 5), if_pos hn]
  · simp only [if_neg (by omega : n + 1 ≠ 5), if_neg hn]

theorem actualD5Central_polynomial :
    ActualCartanFibrePolynomial (0 : Vec K) = X K ^ 2 + Y K * Z K ^ 2 + Y K ^ 4 := by
  have hp : orbitProduct (0 : Vec K) = 0 := by simp [orbitProduct]
  simp [ActualCartanFibrePolynomial, hp, actualD5Central_familyG, Polynomial.eval₂_pow]

def axis (j i : Fin 3) : Polynomial (Raw K) :=
  Polynomial.C (MvPolynomial.X i) + if j = i then Polynomial.X else 0

def partialAxis (j : Fin 3) : Raw K :=
  Polynomial.eval 0 (Polynomial.derivative
    (MvPolynomial.eval₂Hom
      ((Polynomial.C : Raw K →+* Polynomial (Raw K)).comp
        (MvPolynomial.C : K →+* Raw K)) (axis K j) (ActualCartanFibrePolynomial (0 : Vec K))))

theorem actualD5Central_partial_x : partialAxis K 0 = 2 * X K := by
  simp only [partialAxis, actualD5Central_polynomial, map_add, map_pow, map_mul, MvPolynomial.eval₂Hom_X']
  simp [axis, Polynomial.derivative_pow]
  all_goals ring

theorem actualD5Central_partial_y : partialAxis K 1 = Z K ^ 2 + 4 * Y K ^ 3 := by
  simp only [partialAxis, actualD5Central_polynomial, map_add, map_pow, map_mul, MvPolynomial.eval₂Hom_X']
  simp [axis, Polynomial.derivative_pow]
  all_goals ring

theorem actualD5Central_partial_z : partialAxis K 2 = 2 * (Y K * Z K) := by
  simp only [partialAxis, actualD5Central_polynomial, map_add, map_pow, map_mul, MvPolynomial.eval₂Hom_X']
  simp [axis, Polynomial.derivative_pow]
  all_goals ring

#print axioms actualD5Central_familyG
#print axioms actualD5Central_polynomial
#print axioms actualD5Central_partial_x
#print axioms actualD5Central_partial_y
#print axioms actualD5Central_partial_z
end HigherReconstruction.D5Contact.Formal.Geometry.Weyl.CentralTjurina
