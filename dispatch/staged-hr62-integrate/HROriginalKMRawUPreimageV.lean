import HROriginalKMRawUIntoSix

/-! The V part of the native glued target pulls back to the actual
D(V) in every entire original raw U frame. The complementary P_u
piece is checked by its genuine native common graph square. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.HROriginalKMTwoChartGlue
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMRawUPreimageV

open HROriginalFirstRefinement HROriginalSecondSixthGlue OriginalRatioAmbient.HROriginalSecondVAtlasGlue
open OriginalRatioAmbient.HROriginalSecondVAtlasCommonGlued HROriginalKMRawVNativeLanding
open HROriginalKMRawUIntoSix HROriginalKMRawULandingPieces HROriginalKMRawUVDenseNative
open HROriginalKMRawUCoverNativeOpens HROriginalKMRawUCoverNative HROriginalKMRawUTwoOpenOverlap
open HROriginalKMRestrictNativeOverlap
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (f : Fin 4 → Bool)

attribute [local instance] oldCommonToVAtlas_open oldVDenseUToPu_open

def sixOriginalVPart : vOriginalGlued K ⟶ literalSixChartScheme K :=
  includeChart (oldCommonToVAtlas K) (oldVDenseUToPu K) false

theorem sixOriginalVPart_open : IsOpenImmersion (sixOriginalVPart K) :=
  includeChart_open (oldCommonToVAtlas K) (oldVDenseUToPu K) false

def rawUVToSixVPart : actualRawUVChart K f ⟶ vOriginalGlued K :=
  actualRawUVToV K f ≫ originalRawVIntoVAtlas K f

private theorem rawUVToSixVPart_reads :
    actualRawUVIncl K f ≫ actualRawUIntoSix K f = rawUVToSixVPart K f ≫ sixOriginalVPart K := by
  exact (actualRawUIntoSix_reads K f false).trans (by
    simp only [rawUCoverLanding, actualRawUVLanding, rawUVToSixVPart, sixOriginalVPart, originalRawVIntoSix, Category.assoc])

theorem rawUPu_to_sixVPart_pullback :
    IsPullback (actualRawDenseToUPu K f) (oldCommonToVAtlas K)
      (actualRawUPuLanding K f) (sixOriginalVPart K) := by
  letI := actualRawUPuToSixth_open K f
  have x := exactOverlapRestricted (literalSixChartCommonPullback K).flip
    (actualRawDenseToUPu K f) (oldCommonToVAtlas K) (actualRawUPuToSixth K f) (𝟙 (vOriginalGlued K))
    (actualRawDense_alt_to_sixth K f) (Category.comp_id _)
  simpa only [actualRawUPuLanding, literalSixChartIncl, sixOriginalVPart, Category.id_comp] using x

private theorem raw_preimage_range {A B C W : Scheme.{u}} {p : A ⟶ C} {q : B ⟶ C}
    [IsOpenImmersion q] {a : W ⟶ A} {b : W ⟶ B} (h : IsPullback a b p q) :
    Set.range a.base = p.base ⁻¹' Set.range q.base := by
  let e := h.isoPullback
  have hf : e.hom ≫ pullback.fst p q = a := h.isoPullback_hom_fst
  have hi : e.inv ≫ a = pullback.fst p q := h.isoPullback_inv_fst
  calc
    _ = Set.range (pullback.fst p q).base := by
      ext y
      constructor
      · rintro ⟨z, hz⟩
        exact ⟨e.hom.base z, by rwa [← Scheme.comp_base_apply, hf]⟩
      · rintro ⟨z, hz⟩
        exact ⟨e.inv.base z, by rwa [← Scheme.comp_base_apply, hi]⟩
    _ = _ := IsOpenImmersion.range_pullback_fst_of_right p q

theorem rawU_sixVPart_range :
    Set.range (actualRawUVIncl K f).base =
      (actualRawUIntoSix K f).base ⁻¹' Set.range (sixOriginalVPart K).base := by
  letI := sixOriginalVPart_open K
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨(rawUVToSixVPart K f).base y, ?_⟩
    have h := congrArg (fun k : actualRawUVChart K f ⟶ literalSixChartScheme K => k.base y)
      (rawUVToSixVPart_reads K f).symm
    simpa only [Scheme.comp_base_apply] using h
  · intro hx
    obtain ⟨a, z, hz⟩ := actualRawUCover_jointly K f x
    cases a with
    | false => exact ⟨z, hz⟩
    | true =>
      have h : (actualRawUPuIncl K f).base z = x := hz
      have hp : (actualRawUPuIncl K f ≫ actualRawUIntoSix K f) = actualRawUPuLanding K f :=
        actualRawUIntoSix_reads K f true
      have hmem : (actualRawUPuLanding K f).base z ∈ Set.range (sixOriginalVPart K).base := by
        rw [← hp, Scheme.comp_base_apply, h]
        exact hx
      have hZ : z ∈ Set.range (actualRawDenseToUPu K f).base :=
        (raw_preimage_range (rawUPu_to_sixVPart_pullback K f)).symm ▸ hmem
      obtain ⟨y, hy⟩ := hZ
      refine ⟨(actualRawDenseToUV K f).base y, ?_⟩
      rw [← Scheme.comp_base_apply, actualRawDenseToUV_incl, ← actualRawDenseToUPu_incl, Scheme.comp_base_apply, hy]
      exact h

theorem rawU_sixVPart_pullback :
    IsPullback (actualRawUVIncl K f) (rawUVToSixVPart K f) (actualRawUIntoSix K f) (sixOriginalVPart K) := by
  letI := actualRawUVIncl_open K f
  letI := sixOriginalVPart_open K
  let p := actualRawUIntoSix K f
  let q := sixOriginalVPart K
  let e := IsOpenImmersion.isoOfRangeEq (actualRawUVIncl K f) (pullback.fst p q) (by
    rw [IsOpenImmersion.range_pullback_fst_of_right]
    exact rawU_sixVPart_range K f)
  have e₀ : e.hom ≫ pullback.fst p q = actualRawUVIncl K f :=
    IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have e₁ : e.hom ≫ pullback.snd p q = rawUVToSixVPart K f := by
    apply (cancel_mono q).mp
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, e₀, rawUVToSixVPart_reads]
  exact IsPullback.of_iso_pullback ⟨rawUVToSixVPart_reads K f⟩ e e₀ e₁

#print axioms rawUPu_to_sixVPart_pullback
#print axioms rawU_sixVPart_range
#print axioms rawU_sixVPart_pullback

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMRawUPreimageV
