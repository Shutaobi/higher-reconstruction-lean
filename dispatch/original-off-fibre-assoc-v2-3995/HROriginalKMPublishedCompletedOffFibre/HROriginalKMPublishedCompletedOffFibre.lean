import HROriginalKMPublishedIndependentOffIso
import HROriginalKMPublishedCompletedResidueFibre

/-! Off the literal completed marked section, the exact original
field fibre is isomorphic to its base point scheme through its actual
second projection. This uses the true restrictions and their scheme
pullback universal properties, not a dimension-zero substitute. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
open GenericDoubleRoot Weyl Singular
open HROriginalCompletedOffSectionIso HROriginalPublishedIndependentOffIso
open HROriginalPublishedIndependentCompleted HROriginalKMPrincipalRingScheme
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)
variable {F : Type u} [Field F] (ρ : Local.BaseRing c →+* F)

theorem publishedCompletedOffField_identity_square
    (hU : ∀ y : PrimeSpectrum F, (exactSpecMap ρ).base y ∈ (originalCompletedOffSectionOpen c).1) :
    ∃ s : Spec (CommRingCat.of F) ⟶ publishedIndependentCompleted K c i hi,
      IsPullback s (𝟙 _) (publishedIndependentCompletedContraction K c i hi) (exactSpecMap ρ) := by
  let p := publishedIndependentCompletedContraction K c i hi
  let U := originalCompletedOffSectionOpen c
  let j := exactSpecMap ρ
  have hR : Set.range j.base ⊆ Set.range U.ι.base := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y, rfl⟩
    exact hU y
  let q : Spec (CommRingCat.of F) ⟶ U := IsOpenImmersion.lift U.ι j hR
  have hq : q ≫ U.ι = j := IsOpenImmersion.lift_fac _ _ _
  letI : IsIso (p ∣_ U) := publishedIndependentCompleted_offSection_isIso c i hi
  let s : Spec (CommRingCat.of F) ⟶ (p ⁻¹ᵁ U).toScheme := q ≫ inv (p ∣_ U)
  have hs : IsPullback s (𝟙 _) (p ∣_ U) q :=
    IsPullback.of_vert_isIso ⟨by rw [Category.id_comp, show s = q ≫ inv (p ∣_ U) from rfl,
      Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩
  have ht : IsPullback (s ≫ (p ⁻¹ᵁ U).ι) (𝟙 _) p (q ≫ U.ι) :=
    hs.paste_horiz (isPullback_morphismRestrict p U).flip
  rw [hq] at ht
  exact ⟨_, ht⟩

theorem publishedCompletedOffField_toField_isIso
    (hU : ∀ y : PrimeSpectrum F, (exactSpecMap ρ).base y ∈ (originalCompletedOffSectionOpen c).1) :
    IsIso (publishedCompletedFieldFibre_toField K c i hi ρ) := by
  obtain ⟨s, hs⟩ := publishedCompletedOffField_identity_square K c i hi ρ hU
  let h := publishedCompletedFieldFibre_isPullback K c i hi ρ
  let e := h.isoIsPullback _ _ hs
  have he : e.hom ≫ 𝟙 _ = publishedCompletedFieldFibre_toField K c i hi ρ :=
    h.isoIsPullback_hom_snd _ _ hs
  rw [Category.comp_id] at he
  rw [← he]
  infer_instance

theorem publishedCompletedOffResidue_toField_isIso
    (x : PrimeSpectrum (Local.BaseRing c)) (hx : x ∈ (originalCompletedOffSectionOpen c).1) :
    IsIso (publishedCompletedFieldFibre_toField K c i hi (originalCompletedResidueRead c x)) := by
  apply publishedCompletedOffField_toField_isIso
  intro y
  rw [originalCompletedResidueTest_hits]
  exact hx

#print axioms publishedCompletedOffField_identity_square
#print axioms publishedCompletedOffField_toField_isIso
#print axioms publishedCompletedOffResidue_toField_isIso
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
