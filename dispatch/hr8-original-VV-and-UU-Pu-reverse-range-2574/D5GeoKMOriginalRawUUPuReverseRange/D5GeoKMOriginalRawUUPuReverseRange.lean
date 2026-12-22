import D5GeoKMUniversalOriginalWholeRawUSixthPu
import HROriginalKMRawGraphPrincipalOpens
import D5GeoKMUniversalOriginalVArbitraryFrameLocalizedRead

/-! Reverse range for the actual original u-u overlap on its two P_u
pieces. Equal primes in the *same* original sixth ring force every
f/g changing variable in the actual raw f frame to be nonzero there.
The result reads the literal rawSameSideDen with no previous V inversion. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open UniversalResidual RawProjectiveMixedSwitch HROriginalKMRawGraphPrincipalOpens
open scoped BigOperators
universe u v
variable (K : Type u) [Field K] [CharZero K]

local instance rawUUPuReverseAmbientRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance rawUUPuReverseChartRing (f : Fin 4 → Bool) : CommRing (OriginalRawFrameClosureRing K false f) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K false f))

private theorem rawUUPu_prime_avoidsUnit {A : Type v} [CommRing A] (p : PrimeSpectrum A) {x : A}
    (hx : IsUnit x) : x ∉ p.asIdeal := by
  intro ha
  obtain ⟨u, rfl⟩ := hx
  have h₁ : (1 : A) ∈ p.asIdeal := by
    simpa using p.asIdeal.mul_mem_left (↑u⁻¹ : A) ha
  have ht : (⊤ : Ideal A) ≤ p.asIdeal := by
    intro z _
    simpa only [mul_one] using p.asIdeal.mul_mem_left z h₁
  exact p.isPrime.ne_top (le_antisymm le_top ht)

private theorem rawUUPu_prime_avoidsProduct {A : Type v} [CommRing A] (p : PrimeSpectrum A)
    (J : Finset (Fin 4)) (e : Fin 4 → A) (hne : ∀ j ∈ J, e j ∉ p.asIdeal) :
    (∏ j ∈ J, e j) ∉ p.asIdeal := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact rawUUPu_prime_avoidsUnit p isUnit_one
  | insert j J hj ih =>
    rw [Finset.prod_insert hj]
    intro h
    rcases p.isPrime.mem_or_mem h with h | h
    · exact hne j (Finset.mem_insert_self _ _) h
    · exact ih (fun k hk => hne k (Finset.mem_insert_of_mem hk)) h

private abbrev rawUPuLegScalar (f : Fin 4 → Bool) :
    OldUPrincipal K →+* SixthActualAlternateLocalization K (actualSixthRelativeFrameFlip f) :=
  algebraMap _ _

theorem originalRawUUPu_changedRatio_avoids (f g : Fin 4 → Bool)
    (p : PrimeSpectrum (SixthActualAlternateLocalization K (actualSixthRelativeFrameFlip f)))
    (q : PrimeSpectrum (SixthActualAlternateLocalization K (actualSixthRelativeFrameFlip g)))
    (hpq : PrimeSpectrum.comap (rawUPuLegScalar K f) p = PrimeSpectrum.comap (rawUPuLegScalar K g) q)
    (j : Fin 4) (hj : j ∈ originalVFrameDiff f g) :
    originalWholeRawUSixthPuRead K f (ActualGraphCut.cutRead (firstOriginalUFrameCommon_read K f) (MvPolynomial.X j))
      ∉ p.asIdeal := by
  rw [originalWholeRawUSixthPuRead_X]
  by_cases hF : actualSixthRelativeFrameFlip f j = true
  · exact rawUUPu_prime_avoidsUnit p (isUnit_of_mul_eq_one _ _
      ((mul_comm _ _).trans (ReciprocalFrame.localizedRead_X_flipped_mul (universalSixthGraphRatio K) _ j hF)))
  · have hf : f j = actualSixthStandardFrame j := by
      by_contra hn
      exact hF (by simp [actualSixthRelativeFrameFlip, hn])
    have hg : g j ≠ actualSixthStandardFrame j :=
      fun hh => (originalVFrameDiff_mem f g j).mp hj (hf.trans hh.symm)
    have hG : actualSixthRelativeFrameFlip g j = true := by simp [actualSixthRelativeFrameFlip, hg]
    have hq : universalSixthGraphRatio K j ∉ (PrimeSpectrum.comap (rawUPuLegScalar K g) q).asIdeal := by
      rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap]
      exact rawUUPu_prime_avoidsUnit q
        (isUnit_of_mul_eq_one _ _ (ReciprocalFrame.localizedRead_X_flipped_mul (universalSixthGraphRatio K) _ j hG))
    rw [← hpq] at hq
    rw [ReciprocalFrame.localizedRead_X_unflipped (universalSixthGraphRatio K) _ j hF]
    simpa only [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap] using hq

theorem originalRawUUPu_reverseRange (f g : Fin 4 → Bool)
    (p : PrimeSpectrum (SixthActualAlternateLocalization K (actualSixthRelativeFrameFlip f)))
    (q : PrimeSpectrum (SixthActualAlternateLocalization K (actualSixthRelativeFrameFlip g)))
    (hpq : PrimeSpectrum.comap (rawUPuLegScalar K f) p = PrimeSpectrum.comap (rawUPuLegScalar K g) q) :
    PrimeSpectrum.comap (originalWholeRawUSixthPuRead K f) p ∈
      PrimeSpectrum.basicOpen (rawSameSideDen K false f (originalVFrameDiff f g)) := by
  apply (PrimeSpectrum.mem_basicOpen _ _).mpr
  rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, rawSameSideDen, RawProjectiveMixedSwitch.denominator]
  simp only [map_prod]
  change (∏ j ∈ originalVFrameDiff f g,
    originalWholeRawUSixthPuRead K f (ActualGraphCut.cutRead (firstOriginalUFrameCommon_read K f) (MvPolynomial.X j))) ∉ p.asIdeal
  exact rawUUPu_prime_avoidsProduct p (originalVFrameDiff f g) _ (originalRawUUPu_changedRatio_avoids K f g p q hpq)

#print axioms originalRawUUPu_changedRatio_avoids
#print axioms originalRawUUPu_reverseRange

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
