import D5GeoActualCartanDeformationCoordinates
import D5GeoActualCartanUniversalEquation

/-! The literal original family descends to the polynomial
coefficient family via the same five signed-Weyl coordinates. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl
universe u v
variable {A : Type u} {B : Type v} [CommRing A] [CommRing B]

def actualD5DeformationPolynomial (a : Fin 5 → A) : MvPolynomial (Fin 3) A :=
  MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2 + MvPolynomial.X 1 ^ 4 +
    MvPolynomial.C (-a 0) * MvPolynomial.X 1 ^ 3 + MvPolynomial.C (a 1) * MvPolynomial.X 1 ^ 2 +
    MvPolynomial.C (-a 2) * MvPolynomial.X 1 + MvPolynomial.C (a 3) +
    MvPolynomial.C (2 * a 4) * MvPolynomial.X 2

theorem actualD5DeformationPolynomial_specializes (b : Vec A) :
    actualD5DeformationPolynomial (actualD5DeformationCoordinates b) = ActualCartanPolynomialOver b := by
  have hp : actualD5DeformationCoordinates b 4 = orbitProduct b := rfl
  simp only [ActualCartanPolynomialOver, actualD5_familyG_deformationCoordinates, Polynomial.eval₂_add,
    Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
    actualD5DeformationPolynomial, hp]
  ring

theorem actualD5DeformationPolynomial_map (f : A →+* B) (a : Fin 5 → A) :
    MvPolynomial.map f (actualD5DeformationPolynomial a) = actualD5DeformationPolynomial (f ∘ a) := by
  have h2 : f (2 : A) = (2 : B) := map_ofNat f 2
  simp [actualD5DeformationPolynomial, h2]

abbrev D5DeformationCoefficientRing (K : Type u) [CommRing K] := MvPolynomial (Fin 5) K

def actualD5DeformationBaseRead (K : Type u) [CommRing K] :
    D5DeformationCoefficientRing K →+* ActualCartanParameterRing K :=
  MvPolynomial.eval₂Hom MvPolynomial.C (actualD5DeformationCoordinates (actualCartanUniversalRoot K))

theorem actualD5DeformationPolynomial_reads_universal (K : Type u) [CommRing K] :
    MvPolynomial.map (actualD5DeformationBaseRead K)
      (actualD5DeformationPolynomial (MvPolynomial.X : Fin 5 → D5DeformationCoefficientRing K)) =
    actualCartanUniversalEquation K := by
  rw [actualD5DeformationPolynomial_map, actualCartanUniversalEquation]
  rw [show (actualD5DeformationBaseRead K ∘ MvPolynomial.X) =
      actualD5DeformationCoordinates (actualCartanUniversalRoot K) by
    funext j
    exact MvPolynomial.eval₂Hom_X' _ _ j]
  exact actualD5DeformationPolynomial_specializes (actualCartanUniversalRoot K)

#print axioms actualD5DeformationPolynomial_specializes
#print axioms actualD5DeformationPolynomial_map
#print axioms actualD5DeformationPolynomial_reads_universal
end HigherReconstruction.D5Contact.Formal.Geometry.Weyl
