import HROriginalKMRawAmbientFiveFactorGlobal
import HROriginalKMMarkedP1ChartRange

/-! The literal raw pair open in a fixed frame is the box cut out
by the five actual relative-line projections and the second frame.
No external product or closed-immersion interface is assumed here. -/
open AlgebraicGeometry CategoryTheory
noncomputable section

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawAmbientFiveFactor

open W4Universal UniversalResidual RawProjectiveMixedSwitch HROriginalKMMarkedP1
open HROriginalKMRawOriginalBaseOverlap HROriginalKMOriginalRawAmbientOpenRanges
open HROriginalKMOriginalRawAmbientRefinement HROriginalKMOriginalRawAmbientDescriptors
open HROriginalRawAmbientFiveFlip

universe u
variable (K : Type u) [Field K]

local instance rawPairMarkedBoxRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)

private theorem rawResidualProductBasicOpen (p : PrimeSpectrum (FirstOriginalReciprocalRawFour K))
    (J : Finset (Fin 4)) :
    p ∈ PrimeSpectrum.basicOpen (denominator (FirstUProduct K) J) ↔
      ∀ j ∈ J, p ∈ PrimeSpectrum.basicOpen (ambientMarkedSlot K (some j)) := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    simp [denominator]
  | @insert j J hj hJ =>
    have hprod : denominator (FirstUProduct K) (insert j J) =
        ambientMarkedSlot K (some j) * denominator (FirstUProduct K) J := by
      simp only [denominator, ambientMarkedSlot, Finset.prod_insert hj]
    rw [hprod, PrimeSpectrum.basicOpen_mul]
    change (p ∈ PrimeSpectrum.basicOpen (ambientMarkedSlot K (some j)) ∧
      p ∈ PrimeSpectrum.basicOpen (denominator (FirstUProduct K) J)) ↔ _
    rw [hJ]
    constructor
    · rintro ⟨hfirst, hrest⟩ i hi
      rcases Finset.mem_insert.mp hi with h | h
      · subst i
        exact hfirst
      · exact hrest i h
    · intro h
      exact ⟨h j (Finset.mem_insert_self _ _), fun i hi => h i (Finset.mem_insert_of_mem hi)⟩

theorem rawAmbientPairIncl_range_iff_markedProductBox
    (a b : RawOriginalProjectiveFrame) (p : rawAmbientAffineSpec K) :
    p ∈ Set.range (originalRawAmbientPairIncl K a b).base ↔
      ∀ j : Option (Fin 4), (rawChartToLine K a j).base p ∈
        Set.range (lineInclude (HROriginalWireBase.Raw K) (frameMarks b j)).base := by
  have hbox (j : Option (Fin 4)) :
      (rawChartToLine K a j).base p ∈
          Set.range (lineInclude (HROriginalWireBase.Raw K) (frameMarks b j)).base ↔
        frameMarks a j = frameMarks b j ∨
          p ∈ PrimeSpectrum.basicOpen (ambientMarkedSlot K j) := by
    rw [rawChartToLine, Scheme.comp_base_apply]
    exact lineTestChart_in_chart (originalRawAmbientBaseRead K) (ambientMarkedSlot K j)
      (frameMarks a j) (frameMarks b j) p
  have hpair : p ∈ Set.range (originalRawAmbientPairIncl K a b).base ↔
      (∀ j ∈ originalVFrameDiff a.residual b.residual,
        p ∈ PrimeSpectrum.basicOpen (ambientMarkedSlot K (some j))) ∧
      (a.firstV ≠ b.firstV → p ∈ PrimeSpectrum.basicOpen (ambientMarkedSlot K none)) := by
    have hr := rawAmbientExactIncl_mem K (originalVFrameDiff a.residual b.residual)
      (decide (a.firstV ≠ b.firstV)) p
    change p ∈ Set.range (originalRawAmbientPairIncl K a b).base ↔
      p ∈ PrimeSpectrum.basicOpen (denominator (FirstUProduct K)
        (originalVFrameDiff a.residual b.residual)) ∧
      (decide (a.firstV ≠ b.firstV) = true →
        p ∈ PrimeSpectrum.basicOpen (ambientMarkedSlot K none)) at hr
    refine hr.trans ?_
    constructor
    · intro h
      refine ⟨(rawResidualProductBasicOpen K p _).mp h.1, ?_⟩
      intro hne
      exact h.2 (decide_eq_true hne)
    · intro h
      refine ⟨(rawResidualProductBasicOpen K p _).mpr h.1, ?_⟩
      intro hne
      exact h.2 (of_decide_eq_true hne)
  constructor
  · intro h j
    have hp := hpair.mp h
    apply (hbox j).mpr
    cases j with
    | none =>
      by_cases hfirst : a.firstV = b.firstV
      · exact Or.inl hfirst
      · exact Or.inr (hp.2 hfirst)
    | some j =>
      by_cases hres : a.residual j = b.residual j
      · exact Or.inl hres
      · exact Or.inr (hp.1 j ((originalVFrameDiff_mem a.residual b.residual j).mpr hres))
  · intro h
    refine hpair.mpr ⟨?_, ?_⟩
    · intro j hj
      exact ((hbox (some j)).mp (h (some j))).resolve_left
        ((originalVFrameDiff_mem a.residual b.residual j).mp hj)
    · intro hne
      exact ((hbox none).mp (h none)).resolve_left hne

#print axioms rawAmbientPairIncl_range_iff_markedProductBox

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawAmbientFiveFactor
end
