import HROriginalKMPublishedRawCompletedDyFrameOpen
import HROriginalKMPublishedCompletedBirationalOpen
import HROriginalKMPublishedCompletedGraphIntoAmbient

/-! The D(dy) graph in the actual completed projective ambient is
literally a graph *over the same target D(dy)*. This follows by
restricting the already identified off-section isomorphism; the
ambient projection reads the original contraction. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbient
open GenericDoubleRoot Weyl Singular
open HROriginalPublishedIndependentCompleted HROriginalPublishedIndependentOffIso
open HROriginalCompletedOffSectionIso
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem publishedCompletedContraction_Dy_restrict_isIso :
    IsIso ((publishedIndependentCompletedContraction K c i hi) ∣_ originalCompletedDyTargetOpen K c) := by
  let p := publishedIndependentCompletedContraction K c i hi
  let D := originalCompletedDyTargetOpen K c
  let V := originalCompletedOffSectionOpen c
  have hD : D ≤ V := by
    change PrimeSpectrum.basicOpen (Local.dy c) ≤
      PrimeSpectrum.basicOpen (Local.dy c) ⊔ PrimeSpectrum.basicOpen (Local.dz c)
    exact le_sup_left
  have hr : Set.range D.ι.base ⊆ Set.range V.ι.base := by
    rw [Scheme.Opens.range_ι, Scheme.Opens.range_ι]
    exact hD
  let q : (D : Scheme.{u}) ⟶ V := IsOpenImmersion.lift V.ι D.ι hr
  have hq : q ≫ V.ι = D.ι := IsOpenImmersion.lift_fac _ _ _
  letI : IsIso (p ∣_ V) := publishedIndependentCompleted_offSection_isIso c i hi
  let s : (D : Scheme.{u}) ⟶ (p ⁻¹ᵁ V).toScheme := q ≫ inv (p ∣_ V)
  have hs : IsPullback s (𝟙 _) (p ∣_ V) q :=
    IsPullback.of_vert_isIso ⟨by rw [Category.id_comp, show s = q ≫ inv (p ∣_ V) from rfl,
      Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩
  have ht : IsPullback (s ≫ (p ⁻¹ᵁ V).ι) (𝟙 _) p (q ≫ V.ι) :=
    hs.paste_horiz (isPullback_morphismRestrict p V).flip
  rw [hq] at ht
  let T := (isPullback_morphismRestrict p D).flip
  let e := T.isoIsPullback _ _ ht
  have he : e.hom ≫ 𝟙 _ = p ∣_ D := T.isoIsPullback_hom_snd _ _ ht
  rw [Category.comp_id] at he
  change IsIso (p ∣_ D)
  rw [← he]
  infer_instance

def publishedCompletedDyGraph :
    (originalCompletedDyTargetOpen K c : Scheme.{u}) ⟶ completedOriginalAmbient K c i hi := by
  letI := publishedCompletedContraction_Dy_restrict_isIso K c i hi
  exact inv ((publishedIndependentCompletedContraction K c i hi) ∣_ originalCompletedDyTargetOpen K c) ≫
    (publishedCompletedDySourceOpen K c i hi).ι ≫ publishedCompletedIntoAmbient K c i hi

theorem publishedCompletedDyGraph_over_originalTarget :
    publishedCompletedDyGraph K c i hi ≫ completedOriginalAmbientToBase K c i hi =
      (originalCompletedDyTargetOpen K c).ι := by
  let p := publishedIndependentCompletedContraction K c i hi
  let D := originalCompletedDyTargetOpen K c
  letI : IsIso (p ∣_ D) := publishedCompletedContraction_Dy_restrict_isIso K c i hi
  change (inv (p ∣_ D) ≫ (p ⁻¹ᵁ D).ι ≫ publishedCompletedIntoAmbient K c i hi) ≫
    completedOriginalAmbientToBase K c i hi = D.ι
  have h := ((isPullback_morphismRestrict p D).flip).w
  change (p ⁻¹ᵁ D).ι ≫ p = (p ∣_ D) ≫ D.ι at h
  rw [Category.assoc, Category.assoc, publishedCompletedIntoAmbient_reads_target,
    show publishedIndependentCompletedContraction K c i hi = p from rfl, h,
    ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]

#print axioms publishedCompletedContraction_Dy_restrict_isIso
#print axioms publishedCompletedDyGraph_over_originalTarget
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbient
