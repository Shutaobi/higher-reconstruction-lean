import D5GeoKMOriginalVFramePivotRangeAtoms
import D5GeoKMUniversalOriginalVArbitraryFrameLocalizedRead

/-! Reverse range for the actual normalized original v-v overlap.
If two pivot-patch points have the same point in their *same* named
pivot, every changed f/g ratio is nonvanishing in the whole original
f frame. Thus the prime lies in the literal indicated pair main open. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual

open W4Universal OriginalRatioAmbient
open scoped BigOperators
universe u v
variable (K : Type u) [Field K] [CharZero K]

private theorem frameRange_prime_avoidsUnit {A : Type v} [CommRing A] (p : PrimeSpectrum A) {x : A}
    (hx : IsUnit x) : x ∉ p.asIdeal := by
  intro ha
  obtain ⟨u, rfl⟩ := hx
  have h₁ : (1 : A) ∈ p.asIdeal := by
    simpa using p.asIdeal.mul_mem_left (↑u⁻¹ : A) ha
  have ht : (⊤ : Ideal A) ≤ p.asIdeal := by
    intro a _
    simpa only [mul_one] using p.asIdeal.mul_mem_left a h₁
  exact p.isPrime.ne_top (le_antisymm le_top ht)

private theorem frameRange_prime_avoidsProduct {A : Type v} [CommRing A] (p : PrimeSpectrum A)
    (J : Finset (Fin 4)) (e : Fin 4 → A) (hne : ∀ j ∈ J, e j ∉ p.asIdeal) :
    (∏ j ∈ J, e j) ∉ p.asIdeal := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact frameRange_prime_avoidsUnit p isUnit_one
  | insert s J hs ih =>
    rw [Finset.prod_insert hs]
    intro h
    rcases p.isPrime.mem_or_mem h with h | h
    · exact hne s (Finset.mem_insert_self _ _) h
    · exact ih (fun j hj => hne j (Finset.mem_insert_of_mem hj)) h

theorem actualOriginalVFramePivotOverlap_changedRatio_avoids (f g : Fin 4 → Bool) (i : Fin 5)
    (p : PrimeSpectrum (SwitchedPivot K i (actualOriginalVChangingSlots f i)))
    (q : PrimeSpectrum (SwitchedPivot K i (actualOriginalVChangingSlots g i)))
    (h : PrimeSpectrum.comap (openSwitchedPivot K i (actualOriginalVChangingSlots f i)) p =
      PrimeSpectrum.comap (openSwitchedPivot K i (actualOriginalVChangingSlots g i)) q)
    (j : Fin 4) (hj : j ∈ originalVFrameDiff f g) :
    actualOriginalVFramePivotToRing K f i (actualOriginalVFrameRatioMark K f j) ∉ p.asIdeal := by
  by_cases hF : j ∈ actualOriginalVChangingSlots f i
  · exact frameRange_prime_avoidsUnit p (actualOriginalVFramePivotToRing_coord_changed_unit K f i j hF)
  · have hf : f j = actualOriginalVFrameOfPivot i j :=
      not_not.mp (fun hn => hF ((actualOriginalVChangingSlots_mem f i j).mpr hn))
    have hG : j ∈ actualOriginalVChangingSlots g i := (actualOriginalVChangingSlots_mem g i j).mpr
      (fun hg => (originalVFrameDiff_mem f g j).mp hj (hf.trans hg.symm))
    let x := projectiveValueAt K i j
    have hq : x ∉ (PrimeSpectrum.comap (openSwitchedPivot K i (actualOriginalVChangingSlots g i)) q).asIdeal := by
      rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap]
      exact frameRange_prime_avoidsUnit q (actualPivotCoordinate_unit_on_slots K i (actualOriginalVChangingSlots g i) j hG)
    rw [← h] at hq
    rw [actualOriginalVFramePivotToRing_coord_unchanged K f i j hF]
    simpa only [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap] using hq

theorem actualOriginalVFramePivotOverlap_reverseRange (f g : Fin 4 → Bool) (i : Fin 5)
    (p : PrimeSpectrum (SwitchedPivot K i (actualOriginalVChangingSlots f i)))
    (q : PrimeSpectrum (SwitchedPivot K i (actualOriginalVChangingSlots g i)))
    (h : PrimeSpectrum.comap (openSwitchedPivot K i (actualOriginalVChangingSlots f i)) p =
      PrimeSpectrum.comap (openSwitchedPivot K i (actualOriginalVChangingSlots g i)) q) :
    PrimeSpectrum.comap (actualOriginalVFramePivotToRing K f i) p ∈
      PrimeSpectrum.basicOpen
        (ActualGraphCut.cutRead (actualOriginalVFrameRead K f) (switchDenominator K (originalVFrameDiff f g))) := by
  apply (PrimeSpectrum.mem_basicOpen _ _).mpr
  rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, switchDenominator]
  simp only [map_prod]
  change (∏ j ∈ originalVFrameDiff f g,
      actualOriginalVFramePivotToRing K f i (actualOriginalVFrameRatioMark K f j)) ∉ p.asIdeal
  exact frameRange_prime_avoidsProduct p (originalVFrameDiff f g) _
    (actualOriginalVFramePivotOverlap_changedRatio_avoids K f g i p q h)

#print axioms actualOriginalVFramePivotOverlap_changedRatio_avoids
#print axioms actualOriginalVFramePivotOverlap_reverseRange

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual
