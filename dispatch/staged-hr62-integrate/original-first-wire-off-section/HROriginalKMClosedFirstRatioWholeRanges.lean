import HROriginalKMClosedFirstRatioComponentChartRanges
import HROriginalKMClosedFirstRatioTorusChartMap
import HROriginalKMClosedFirstRatioVThreeScheme
import HROriginalKMRelativeOpenCoverCartesian

/-! Native inverse images on the whole fifth P¹. They are its
left affine half, its same right affine half on both V₂,V₃,
and its one actual common torus on V₀,V₁,V₄. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedSixthMixedLaurent
open GenericDoubleRoot Weyl Singular HROriginalPublishedNamedFibre HROriginalKMClosedVSpecialization
open HROriginalChartFieldFibre HROriginalKMPrincipalRingScheme
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMRelativeOpenCoverRanges
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMRelativeOpenCoverCartesian
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

omit [CharZero K] in
private theorem fifthBasicPow_imp {n : ℕ} (hn : n ≠ 0) (x : PrimeSpectrum (LineAffineRing K)) :
    x ∈ PrimeSpectrum.basicOpen ((lineX K)^n) → x ∈ PrimeSpectrum.basicOpen (lineX K) := by
  cases n with
  | zero => exact (hn rfl).elim
  | succ n =>
    change (lineX K)^n.succ ∉ x.asIdeal → lineX K ∉ x.asIdeal
    intro h hx
    apply h
    rw [pow_succ]
    exact x.asIdeal.mul_mem_left _ hx

omit [CharZero K] in
private theorem fifthRightHalf_in_left :
    (lineInclude K true).base ⁻¹' Set.range (lineInclude K false).base =
      (↑(PrimeSpectrum.basicOpen (lineX K)) : Set (PrimeSpectrum (LineAffineRing K))) := by
  letI := lineInclude_isOpen K false
  have h := range_real_left_pullback (lineChart_pair K).flip
  exact h.symm.trans (exactSpec_principalRange (lineOtherRead K) (lineX K)
    (lineCommonFlipEquiv K) (lineCommonFlipEquiv_comp K))

omit [CharZero K] in
private theorem fifthLeftHalf_in_right :
    (lineInclude K false).base ⁻¹' Set.range (lineInclude K true).base =
      (↑(PrimeSpectrum.basicOpen (lineX K)) : Set (PrimeSpectrum (LineAffineRing K))) := by
  letI := lineInclude_isOpen K true
  exact (range_real_left_pullback (lineChart_pair K)).symm.trans (exactPrincipalSpec_range (lineX K))

theorem closedFirstRatioWhole_sixth_inverseRange :
    Set.range (lineInclude K false).base = (closedFirstRatioComponentToActualFibre K c i hi).base ⁻¹'
      Set.range (publishedCompletedNamedFibreChartIncl K c i hi (residue c) none).base := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    change ((lineInclude K false ≫ closedFirstRatioComponentToActualFibre K c i hi).base y) ∈
      Set.range (publishedCompletedNamedFibreChartIncl K c i hi (residue c) none).base
    rw [closedFirstRatioComponentToActualFibre_left]
    exact ⟨(closedFirstRatioComponentLeft K c i hi).base y,rfl⟩
  · intro hx
    obtain ⟨b,y,rfl⟩ := lineChart_cover K x
    cases b
    · exact ⟨y,rfl⟩
    · change y ∈ (lineInclude K true ≫ closedFirstRatioComponentToActualFibre K c i hi).base ⁻¹'
        Set.range (publishedCompletedNamedFibreChartIncl K c i hi (residue c) none).base at hx
      rw [closedFirstRatioComponentToActualFibre_right, closedFirstRatioComponentRight_preimage] at hx
      change y ∈ (lineInclude K true).base ⁻¹' Set.range (lineInclude K false).base
      rw [fifthRightHalf_in_left]
      exact fifthBasicPow_imp K (n := 6) (by decide) y hx

private theorem closedFirstRatioWhole_right_inverseRange
    (r : Fin 5) (m : lineAffine K ⟶ publishedCompletedNamedFibreChart K c i hi (residue c) (some r))
    (hm : lineInclude K true ≫ closedFirstRatioComponentToActualFibre K c i hi =
      m ≫ publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some r)) :
    Set.range (lineInclude K true).base = (closedFirstRatioComponentToActualFibre K c i hi).base ⁻¹'
      Set.range (publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some r)).base := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    change ((lineInclude K true ≫ closedFirstRatioComponentToActualFibre K c i hi).base y) ∈
      Set.range (publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some r)).base
    rw [hm]
    exact ⟨m.base y,rfl⟩
  · intro hx
    obtain ⟨b,y,rfl⟩ := lineChart_cover K x
    cases b
    · change y ∈ (lineInclude K false ≫ closedFirstRatioComponentToActualFibre K c i hi).base ⁻¹'
        Set.range (publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some r)).base at hx
      have hn : (some r : Option (Fin 5)) ≠ none := by simp
      rw [closedFirstRatioComponentToActualFibre_left, closedFirstRatioComponentLeft_preimage, if_neg hn] at hx
      change y ∈ (lineInclude K false).base ⁻¹' Set.range (lineInclude K true).base
      rw [fifthLeftHalf_in_right]
      exact hx
    · exact ⟨y,rfl⟩

theorem closedFirstRatioWhole_VTwo_inverseRange :
    Set.range (lineInclude K true).base = (closedFirstRatioComponentToActualFibre K c i hi).base ⁻¹'
      Set.range (publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some 2)).base :=
  closedFirstRatioWhole_right_inverseRange K c i hi 2 (closedFirstRatioComponentRight K c i hi)
    (closedFirstRatioComponentToActualFibre_right K c i hi)

theorem closedFirstRatioWhole_VThree_inverseRange :
    Set.range (lineInclude K true).base = (closedFirstRatioComponentToActualFibre K c i hi).base ⁻¹'
      Set.range (publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some 3)).base :=
  closedFirstRatioWhole_right_inverseRange K c i hi 3 (closedFirstRatioVThreeMap K c i hi)
    (closedFirstRatioComponentToActualFibre_VThree K c i hi)

theorem closedFirstRatioWhole_torus_inverseRange (r : Fin 5) (hr : r=0 ∨ r=1 ∨ r=4) :
    Set.range (closedFirstRatioTorusIncl K).base = (closedFirstRatioComponentToActualFibre K c i hi).base ⁻¹'
      Set.range (publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some r)).base := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    change ((closedFirstRatioTorusIncl K ≫ closedFirstRatioComponentToActualFibre K c i hi).base y) ∈
      Set.range (publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some r)).base
    rw [closedFirstRatioTorusInflate]
    exact ⟨(closedFirstRatioTorusMap K c i hi r).base y,rfl⟩
  · intro hx
    obtain ⟨b,y,rfl⟩ := lineChart_cover K x
    cases b
    · change y ∈ (lineInclude K false ≫ closedFirstRatioComponentToActualFibre K c i hi).base ⁻¹'
        Set.range (publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some r)).base at hx
      have hn : (some r : Option (Fin 5)) ≠ none := by simp
      rw [closedFirstRatioComponentToActualFibre_left, closedFirstRatioComponentLeft_preimage, if_neg hn] at hx
      have h : y ∈ Set.range (lineLeft K).base := by
        change y ∈ Set.range (exactPrincipalSpec (lineX K)).base
        rw [exactPrincipalSpec_range]
        exact hx
      obtain ⟨z,rfl⟩ := h
      exact ⟨z,rfl⟩
    · change y ∈ (lineInclude K true ≫ closedFirstRatioComponentToActualFibre K c i hi).base ⁻¹'
        Set.range (publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some r)).base at hx
      rw [closedFirstRatioComponentToActualFibre_right, closedFirstRatioComponentRight_preimage] at hx
      have hn : closedVTranslatedTwoExp r ≠ 0 := by
        rcases hr with h | h | h <;> subst r <;> decide
      have h : y ∈ Set.range (lineRight K).base := by
        change y ∈ Set.range (exactSpecMap (lineOtherRead K)).base
        rw [exactSpec_principalRange (lineOtherRead K) (lineX K) (lineCommonFlipEquiv K) (lineCommonFlipEquiv_comp K)]
        exact fifthBasicPow_imp K hn y hx
      obtain ⟨z,rfl⟩ := h
      exact ⟨z,congrArg (fun t : lineCommon K ⟶ markedP1 K => t.base z) (lineOverlap_agrees K)⟩

#print axioms closedFirstRatioWhole_sixth_inverseRange
#print axioms closedFirstRatioWhole_VTwo_inverseRange
#print axioms closedFirstRatioWhole_VThree_inverseRange
#print axioms closedFirstRatioWhole_torus_inverseRange
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedSixthMixedLaurent
