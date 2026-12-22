import HROriginalKMClosedVChainBranchActualChartRanges
import HROriginalKMRelativeOpenCoverCartesian

/-! Each chain P¹ has exactly its two expected inverse affine
charts in the actual closed fibre, with their original Cartesian
legs; all other original chart inverse images are empty. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedAdjacentVPair
open GenericDoubleRoot Weyl Singular HROriginalPublishedNamedFibre HROriginalKMPrincipalRingScheme
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMRelativeOpenCoverRanges
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMRelativeOpenCoverCartesian
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1) (j : Fin 4)

private theorem range_from_two_cover {A X Z : Type u} (l r : A → X) (f : X → Z) (T : Set Z)
    (hcover : ∀ x, x ∈ Set.range l ∨ x ∈ Set.range r)
    (hl : ∀ y, f (l y) ∈ T) (hr : ∀ y, f (r y) ∈ T ↔ r y ∈ Set.range l) :
    Set.range l = f ⁻¹' T := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact hl y
  · intro h
    rcases hcover x with h' | ⟨y,rfl⟩
    · exact h'
    · exact (hr y).mp h

omit [CharZero K] in
private theorem closedVLineCoverOr (x : markedP1 K) :
    x ∈ Set.range (lineInclude K false).base ∨ x ∈ Set.range (lineInclude K true).base := by
  obtain ⟨b,y,h⟩ := lineChart_cover K x
  cases b
  · exact Or.inl ⟨y,h⟩
  · exact Or.inr ⟨y,h⟩

omit [CharZero K] in
private theorem closedVLineRight_preimageLeft :
    (lineInclude K true).base ⁻¹' Set.range (lineInclude K false).base =
      (↑(PrimeSpectrum.basicOpen (lineX K)) : Set (PrimeSpectrum (LineAffineRing K))) := by
  letI := lineInclude_isOpen K false
  have h := range_real_left_pullback (lineChart_pair K).flip
  exact h.symm.trans (exactSpec_principalRange (lineOtherRead K) (lineX K)
    (lineCommonFlipEquiv K) (lineCommonFlipEquiv_comp K))

omit [CharZero K] in
private theorem closedVLineLeft_preimageRight :
    (lineInclude K false).base ⁻¹' Set.range (lineInclude K true).base =
      (↑(PrimeSpectrum.basicOpen (lineX K)) : Set (PrimeSpectrum (LineAffineRing K))) := by
  letI := lineInclude_isOpen K true
  exact (range_real_left_pullback (lineChart_pair K)).symm.trans (exactPrincipalSpec_range (lineX K))

private theorem closedVChainLeftOwn_ne_right :
    (some j.castSucc : Option (Fin 5)) ≠ some j.succ := by
  intro h
  have h' := congrArg Fin.val (Option.some.inj h)
  change j.val=j.val+1 at h'
  omega

theorem closedVChainBranch_left_inverseRange :
    Set.range (lineInclude K false).base = (closedVChainBranchToActualFibre K c i hi j).base ⁻¹'
      Set.range (publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some j.castSucc)).base := by
  let F := closedVChainBranchToActualFibre K c i hi j
  let J := publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some j.castSucc)
  apply range_from_two_cover (lineInclude K false).base (lineInclude K true).base F.base (Set.range J.base)
      (closedVLineCoverOr K)
  · intro x
    change ((lineInclude K false ≫ F).base x) ∈ Set.range J.base
    rw [closedVChainBranchToActualFibre_left]
    exact ⟨(closedVChainBranchLeftMap K c i hi j).base x,rfl⟩
  · intro x
    change x ∈ ((lineInclude K true ≫ F).base ⁻¹' Set.range J.base) ↔
      x ∈ ((lineInclude K true).base ⁻¹' Set.range (lineInclude K false).base)
    rw [closedVChainBranchToActualFibre_right, closedVChainBranchRightMap_preimage,
      closedVLineRight_preimageLeft]
    rw [closedVChainRightChartDen, if_neg (closedVChainLeftOwn_ne_right K j), if_pos rfl]

theorem closedVChainBranch_right_inverseRange :
    Set.range (lineInclude K true).base = (closedVChainBranchToActualFibre K c i hi j).base ⁻¹'
      Set.range (publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some j.succ)).base := by
  let F := closedVChainBranchToActualFibre K c i hi j
  let J := publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some j.succ)
  apply range_from_two_cover (lineInclude K true).base (lineInclude K false).base F.base (Set.range J.base)
      (fun x => (closedVLineCoverOr K x).symm)
  · intro x
    change ((lineInclude K true ≫ F).base x) ∈ Set.range J.base
    rw [closedVChainBranchToActualFibre_right]
    exact ⟨(closedVChainBranchRightMap K c i hi j).base x,rfl⟩
  · intro x
    change x ∈ ((lineInclude K false ≫ F).base ⁻¹' Set.range J.base) ↔
      x ∈ ((lineInclude K false).base ⁻¹' Set.range (lineInclude K true).base)
    rw [closedVChainBranchToActualFibre_left, closedVChainBranchLeftMap_preimage,
      closedVLineLeft_preimageRight]
    rw [closedVChainLeftChartDen, if_neg (Ne.symm (closedVChainLeftOwn_ne_right K j)), if_pos rfl]

theorem closedVChainBranch_left_cartesian :
    IsPullback (lineInclude K false) (closedVChainBranchLeftMap K c i hi j)
      (closedVChainBranchToActualFibre K c i hi j)
      (publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some j.castSucc)) := by
  letI := lineInclude_isOpen K false
  letI := publishedCompletedNamedFibreChart_open K c i hi (residue c) (some j.castSucc)
  exact openCartesian_of_range _ _ (closedVChainBranchToActualFibre_left K c i hi j)
    (closedVChainBranch_left_inverseRange K c i hi j)

theorem closedVChainBranch_right_cartesian :
    IsPullback (lineInclude K true) (closedVChainBranchRightMap K c i hi j)
      (closedVChainBranchToActualFibre K c i hi j)
      (publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some j.succ)) := by
  letI := lineInclude_isOpen K true
  letI := publishedCompletedNamedFibreChart_open K c i hi (residue c) (some j.succ)
  exact openCartesian_of_range _ _ (closedVChainBranchToActualFibre_right K c i hi j)
    (closedVChainBranch_right_inverseRange K c i hi j)

theorem closedVChainBranch_other_inverseEmpty (b : Option (Fin 5))
    (hL : b ≠ some j.castSucc) (hR : b ≠ some j.succ) :
    (closedVChainBranchToActualFibre K c i hi j).base ⁻¹'
      Set.range (publishedCompletedNamedFibreChartIncl K c i hi (residue c) b).base = ∅ := by
  ext x
  constructor
  · intro h
    obtain ⟨p,y,rfl⟩ := lineChart_cover K x
    cases p
    · change y ∈ ((lineInclude K false ≫ closedVChainBranchToActualFibre K c i hi j).base ⁻¹'
        Set.range (publishedCompletedNamedFibreChartIncl K c i hi (residue c) b).base) at h
      rw [closedVChainBranchToActualFibre_left, closedVChainBranchLeftMap_preimage, closedVChainLeftChartDen,
        if_neg hL, if_neg hR] at h
      exact False.elim (h (Ideal.zero_mem _))
    · change y ∈ ((lineInclude K true ≫ closedVChainBranchToActualFibre K c i hi j).base ⁻¹'
        Set.range (publishedCompletedNamedFibreChartIncl K c i hi (residue c) b).base) at h
      rw [closedVChainBranchToActualFibre_right, closedVChainBranchRightMap_preimage, closedVChainRightChartDen,
        if_neg hR, if_neg hL] at h
      exact False.elim (h (Ideal.zero_mem _))
  · simp

#print axioms closedVChainBranch_left_cartesian
#print axioms closedVChainBranch_right_cartesian
#print axioms closedVChainBranch_other_inverseEmpty
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedAdjacentVPair
