import D5ActualOriginalOldSixthFieldTensorSurj
import D5ActualOriginalOldSixthFieldZ
import D5ActualFibrePrimeChainsLocalization

/-! The same old sixth affine fibre is the image of its localized
fixed-Z curve and has no chain of three strictly ordered primes.
The assertion allows an empty specialized principal open. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixthPuHPolynomial
open HigherReconstruction.D5Contact.Formal.Geometry.Height
universe u
variable {K F : Type u} [Field K] [CharZero K] [Field F]
variable (rho : HROriginalWireBase.Surface K →+* F)

abbrev OriginalOldSixthFieldZIdeal : Ideal (OriginalOldSixthFieldOpen rho) :=
  Ideal.span
    ({algebraMap (MvPolynomial Bool F) (OriginalOldSixthFieldOpen rho)
        (originalOldSixthFieldZPolynomial rho)} : Set (OriginalOldSixthFieldOpen rho))

def originalOldSixthFieldZQuotient :
    (OriginalOldSixthFieldOpen rho ⧸ OriginalOldSixthFieldZIdeal rho) →+* OriginalOldSixthWireField rho :=
  Ideal.Quotient.lift _ (originalOldSixthFieldOpenToWireFibre rho) (by
    have h : OriginalOldSixthFieldZIdeal rho ≤ RingHom.ker (originalOldSixthFieldOpenToWireFibre rho) := by
      apply Ideal.span_le.mpr
      intro a ha
      have he := Set.mem_singleton_iff.mp ha
      subst a
      change (algebraMap (MvPolynomial Bool F) (OriginalOldSixthFieldOpen rho)
        (originalOldSixthFieldZPolynomial rho)) ∈ RingHom.ker (originalOldSixthFieldOpenToWireFibre rho)
      exact RingHom.mem_ker.mpr (originalOldSixthFieldFromPolynomial_killed rho)
    exact fun _ ha => RingHom.mem_ker.mp (h ha))

theorem originalOldSixthFieldZQuotient_surjective :
    Function.Surjective (originalOldSixthFieldZQuotient rho) := by
  intro z
  obtain ⟨x, hx⟩ := originalOldSixthFieldOpenToWireFibre_surjective rho z
  refine ⟨Ideal.Quotient.mk _ x, ?_⟩
  simpa only [originalOldSixthFieldZQuotient, Ideal.Quotient.lift_mk] using hx

theorem originalOldSixthField_no_two (dim₂ : ActualPolynomialFibreDimensionTwo F)
    (P : Ideal (OriginalOldSixthWireField rho)) (hP : P.IsPrime) : ¬ Two ⊥ P := by
  letI : IsLocalization (Submonoid.powers (originalOldSixthFieldDen rho)) (OriginalOldSixthFieldOpen rho) :=
    inferInstanceAs (IsLocalization.Away (originalOldSixthFieldDen rho)
      (Localization.Away (originalOldSixthFieldDen rho)))
  have hscaled : UnitScaledSurjective (originalOldSixthFieldFromPolynomial rho) :=
    unitScaled_of_localization_and_surjective
      (S := Submonoid.powers (originalOldSixthFieldDen rho))
      (originalOldSixthFieldOpenToWireFibre rho) (originalOldSixthFieldOpenToWireFibre_surjective rho)
  exact no_two_of_killed_nonzero (originalOldSixthFieldFromPolynomial rho) hscaled dim₂
    (originalOldSixthFieldZPolynomial_ne_zero rho) (originalOldSixthFieldFromPolynomial_killed rho) P hP

#print axioms originalOldSixthFieldZQuotient_surjective
#print axioms originalOldSixthField_no_two
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixthPuHPolynomial
end
