import D5GeoKMUniversalSixthActualAlternateFrameLocalization
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-! The original sixth chart needs no extra frame over V=0. On the
entire Pu chart, the four literal ratios have V-orders 2, 1, 0, 1
(up to a unit). The exact alternate-frame denominator therefore
cuts out either the whole chart or its true reciprocal D(V). -/
noncomputable section
open scoped BigOperators
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
universe u
variable (K : Type u) [Field K] [CharZero K]

def actualSixthVExponent (j : Fin 4) : ℕ :=
  if j.val = 3 then 1 else 2 - j.val

theorem actualSixthVExponent_values :
    actualSixthVExponent (0 : Fin 4) = 2 ∧ actualSixthVExponent (1 : Fin 4) = 1 ∧
      actualSixthVExponent (2 : Fin 4) = 0 ∧ actualSixthVExponent (3 : Fin 4) = 1 := by decide

omit [CharZero K] in
private theorem actualSixth_last_lambda_isUnit :
    IsUnit (oldUBaseToPu K (oldULambda K 4)) := by
  have h : oldULambda K 4 ∣ oldUPu K := by
    refine ⟨∏ k ∈ ({4} : Finset (Fin 5))ᶜ, oldULambda K k, ?_⟩
    simpa only [Finset.prod_singleton] using
      (Finset.prod_mul_prod_compl ({4} : Finset (Fin 5)) (oldULambda K)).symm
  exact IsLocalization.Away.isUnit_of_dvd (S := OldUPrincipal K) (oldUCoeff K (oldUPu K))
    (map_dvd (oldUCoeff K) h)

private def actualSixthUnitNumerator (j : Fin 4) : OldUBase K :=
  if j.val = 3 then oldULambda K 4 else oldUH K

private theorem actualSixthUnitNumerator_isUnit (j : Fin 4) :
    IsUnit (oldUBaseToPu K (actualSixthUnitNumerator K j)) := by
  by_cases h : j.val = 3
  · rw [actualSixthUnitNumerator, if_pos h]
    exact actualSixth_last_lambda_isUnit K
  · rw [actualSixthUnitNumerator, if_neg h]
    exact actual_oldU_H_unit_on_universal_Pu K

def actualSixthRegularRatioUnit (j : Fin 4) : (OldUPrincipal K)ˣ :=
  (actualSixthUnitNumerator_isUnit K j).unit *
    (universalSixthGraphDenominator_isUnit K j).unit⁻¹

/-- No reciprocal of V is used in the regular formula, even at V=0. -/
theorem actualSixth_regular_ratio_V_power (j : Fin 4) :
    universalSixthGraphRatio K j =
      (oldUBaseToPu K (oldUV K)) ^ actualSixthVExponent j * ↑(actualSixthRegularRatioUnit K j) := by
  rw [universalSixthGraphRatio, actualSixthRegularRatioUnit, Units.val_mul, IsUnit.unit_spec]
  by_cases h : j.val = 3
  · rw [universalSixthGraphNumerator, if_pos h, actualSixthVExponent, if_pos h,
      actualSixthUnitNumerator, if_pos h, map_mul, pow_one, mul_assoc]
  · rw [universalSixthGraphNumerator, if_neg h, actualSixthVExponent, if_neg h,
      actualSixthUnitNumerator, if_neg h, map_mul, map_pow, mul_assoc]

private def alternatePowerAt (flip : Fin 4 → Bool) (j : Fin 4) : ℕ :=
  if flip j = true then actualSixthVExponent j else 0

def sixthActualAlternateVExponent (flip : Fin 4 → Bool) : ℕ :=
  ∑ j, alternatePowerAt flip j

private def alternateUnitAt (flip : Fin 4 → Bool) (j : Fin 4) : (OldUPrincipal K)ˣ :=
  if flip j = true then actualSixthRegularRatioUnit K j else 1

/-- The exact denominator of an arbitrary alternate original frame,
not a surrogate dense coefficient. -/
theorem sixthActualAlternate_denominator_V_power (flip : Fin 4 → Bool) :
    sixthActualAlternateDenominator K flip =
      (oldUBaseToPu K (oldUV K)) ^ sixthActualAlternateVExponent flip *
        ↑(∏ j, alternateUnitAt K flip j) := by
  classical
  change (∏ j : Fin 4, if flip j = true then universalSixthGraphRatio K j else 1) =
    (oldUBaseToPu K (oldUV K)) ^ (∑ j, alternatePowerAt flip j) * ↑(∏ j, alternateUnitAt K flip j)
  rw [Units.coe_prod, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  by_cases h : flip j = true
  · rw [if_pos h, alternatePowerAt, if_pos h, alternateUnitAt, if_pos h]
    exact actualSixth_regular_ratio_V_power K j
  · simp only [if_neg h, alternatePowerAt, alternateUnitAt, pow_zero, Units.val_one, one_mul]

private theorem basicOpen_mul_unit {A : Type*} [CommRing A] (a : A) (w : Aˣ) :
    PrimeSpectrum.basicOpen (a * (↑w : A)) = PrimeSpectrum.basicOpen a := by
  apply TopologicalSpace.Opens.ext
  apply Set.ext
  intro p
  change p ∈ PrimeSpectrum.basicOpen (a * (↑w : A)) ↔ p ∈ PrimeSpectrum.basicOpen a
  simp only [PrimeSpectrum.mem_basicOpen, Ideal.mul_unit_mem_iff_mem p.asIdeal w.isUnit]

/-- The actual sixth alternate chart has either the original whole
base or its genuine reciprocal principal open, for every prime. -/
theorem sixthActualAlternate_basicOpen (flip : Fin 4 → Bool) :
    PrimeSpectrum.basicOpen (sixthActualAlternateDenominator K flip) =
      if sixthActualAlternateVExponent flip = 0 then ⊤
      else PrimeSpectrum.basicOpen (oldUBaseToPu K (oldUV K)) := by
  rw [sixthActualAlternate_denominator_V_power, basicOpen_mul_unit]
  by_cases h : sixthActualAlternateVExponent flip = 0
  · rw [if_pos h, h, pow_zero, PrimeSpectrum.basicOpen_one]
  · rw [if_neg h, PrimeSpectrum.basicOpen_pow _ _ (Nat.pos_of_ne_zero h)]

#print axioms actualSixthVExponent_values
#print axioms actualSixth_regular_ratio_V_power
#print axioms sixthActualAlternate_denominator_V_power
#print axioms sixthActualAlternate_basicOpen

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
