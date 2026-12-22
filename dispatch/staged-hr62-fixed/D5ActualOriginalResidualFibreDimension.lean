import D5ActualFibrePrimeChains
import D5ActualOriginalResidualFibreQuotient

/-! The five original pivot geometric fibres have no three strictly
ordered prime ideals. The equation and the surjection are exactly
those of the original marked contraction at the same field point. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Height
open GenericDoubleRoot Weyl Singular
universe u
variable {K F : Type u} [Field K] [CharZero K] [Field F]
variable (c i : K) (hi : i ^ 2 = -1) (r : Fin 5) (ρ : Local.BaseRing c →+* F)

theorem originalResidualFibre_no_two (dim₂ : ActualPolynomialFibreDimensionTwo F)
    (P : Ideal (ActualOriginalResidualFibreRing c i hi r ρ)) (hP : P.IsPrime) :
    ¬ Two ⊥ P := by
  let f : MvPolynomial Bool F →+* ActualOriginalResidualFibreRing c i hi r ρ :=
    originalResidualFibreMap r (originalResidualFibreScalar c i hi r ρ)
      (originalResidualFibreFromOld c i hi r ρ)
  have hf : Function.Surjective f := originalResidualFibreMap_surjective c i hi r ρ
  exact no_two_of_killed_nonzero f (unitScaled_of_surjective f hf) dim₂
    (originalResidualFibrePolynomial_nonzero c i hi r ρ)
    (originalResidualFibrePolynomial_killed c i hi r ρ) P hP

#print axioms originalResidualFibre_no_two
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
