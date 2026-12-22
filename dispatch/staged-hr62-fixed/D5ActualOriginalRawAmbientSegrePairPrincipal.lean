import D5ActualOriginalRawAmbientSegreBoxRead
import D5ActualOriginalRawAmbientPairMarkedBox

/-! On the actual chart a, the inverse image of the b standard
Segre chart is the already constructed original pair open.
The denominator is the literal product of the changed slots. -/
open AlgebraicGeometry CategoryTheory
open scoped BigOperators
noncomputable section

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawAmbientFiveFactor

open HROriginalKMMarkedP1 HROriginalKMRawOriginalBaseOverlap
open HROriginalKMOriginalRawAmbientOverPolynomial HROriginalKMOriginalRawAmbientOpenRanges
open HROriginalKMOriginalRawAmbientDescriptors HROriginalRawAmbientFiveFlip

universe u
variable (K : Type u) [Field K]

local instance originalSegreBasicOpenRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)

private theorem originalRawSegreProducts_basicOpen
    (p : PrimeSpectrum (FirstOriginalReciprocalRawFour K)) (F : Finset (Option (Fin 4))) :
    p ∈ PrimeSpectrum.basicOpen (∏ j ∈ F, ambientMarkedSlot K j) ↔
      ∀ j ∈ F, p ∈ PrimeSpectrum.basicOpen (ambientMarkedSlot K j) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert j F hj hF =>
    rw [Finset.prod_insert hj, PrimeSpectrum.basicOpen_mul]
    change (p ∈ PrimeSpectrum.basicOpen (ambientMarkedSlot K j) ∧
      p ∈ PrimeSpectrum.basicOpen (∏ i ∈ F, ambientMarkedSlot K i)) ↔ _
    rw [hF]
    constructor
    · rintro ⟨hhead, htail⟩ i hi
      rcases Finset.mem_insert.mp hi with h | h
      · subst i
        exact hhead
      · exact htail i h
    · intro h
      exact ⟨h j (Finset.mem_insert_self _ _), fun i hi => h i (Finset.mem_insert_of_mem hi)⟩

theorem originalRawSegreBasicOpen_eq_pair (a b : RawOriginalProjectiveFrame)
    (p : rawAmbientAffineSpec K) :
    p ∈ PrimeSpectrum.basicOpen (originalRawSegreMonomial K a (frameMarks b)) ↔
      p ∈ Set.range (originalRawAmbientPairIncl K a b).base := by
  rw [rawAmbientPairIncl_range_iff_markedProductBox, originalRawSegreMonomial,
    originalRawSegreProducts_basicOpen]
  have hbox (i : Option (Fin 4)) :
      (rawChartToLine K a i).base p ∈ Set.range
        (lineInclude (HROriginalWireBase.Raw K) (frameMarks b i)).base ↔
      frameMarks a i = frameMarks b i ∨ p ∈ PrimeSpectrum.basicOpen (ambientMarkedSlot K i) := by
    rw [rawChartToLine, Scheme.comp_base_apply]
    exact lineTestChart_in_chart (originalRawAmbientBaseRead K) (ambientMarkedSlot K i)
      (frameMarks a i) (frameMarks b i) p
  constructor
  · intro h i
    apply (hbox i).mpr
    by_cases hi : frameMarks a i = frameMarks b i
    · exact Or.inl hi
    · exact Or.inr (h i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))
  · intro h i hi
    have hne : frameMarks a i ≠ frameMarks b i := (Finset.mem_filter.mp hi).2
    exact ((hbox i).mp (h i)).resolve_left hne

#print axioms originalRawSegreBasicOpen_eq_pair

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawAmbientFiveFactor
end
