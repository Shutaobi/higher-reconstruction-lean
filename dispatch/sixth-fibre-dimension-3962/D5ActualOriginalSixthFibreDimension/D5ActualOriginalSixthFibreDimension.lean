import D5ActualFibrePrimeChainsLocalization
import D5ActualOriginalSixthFibrePolynomialZCut

/-! Actual sixth geometric fibre: no three distinct strictly
ordered primes. Use precisely the polynomial before localizing Pu·H;
do not assume any scalar choice keeps that denominator nonzero. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixthArcPolynomial
open HigherReconstruction.D5Contact.Formal.Geometry.Height
open GenericDoubleRoot Weyl Singular
universe u
variable {K F : Type u} [Field K] [CharZero K] [Field F]
variable (c i : K) (hi : i ^ 2 = -1) (ρ : Local.BaseRing c →+* F)

theorem originalSixthFibre_no_two (dim₂ : ActualPolynomialFibreDimensionTwo F)
    (P : Ideal (ActualOriginalSixthFibreRing c i hi ρ)) (hP : P.IsPrime) :
    ¬ Two ⊥ P := by
  letI : IsLocalization (Submonoid.powers (originalSixthFibrePuH c ρ))
      (OriginalSixthFibrePolynomialOpen c ρ) :=
    inferInstanceAs (IsLocalization.Away (originalSixthFibrePuH c ρ)
      (Localization.Away (originalSixthFibrePuH c ρ)))
  have hscaled : UnitScaledSurjective (originalSixthFibreFromPolynomial c i hi ρ) :=
    unitScaled_of_localization_and_surjective
      (S := Submonoid.powers (originalSixthFibrePuH c ρ))
      (originalSixthFibrePolynomialToFibre c i hi ρ)
      (originalSixthFibrePolynomialToFibre_surjective c i hi ρ)
  exact no_two_of_killed_nonzero (originalSixthFibreFromPolynomial c i hi ρ) hscaled dim₂
    (originalSixthFibreZBeforeLocalization_ne_zero c i hi ρ)
    (originalSixthFibreFromPolynomial_killed c i hi ρ) P hP

#print axioms originalSixthFibre_no_two
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixthArcPolynomial
end
