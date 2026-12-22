import HROriginalKMPublishedIndependentCompleted
import HROriginalKMOriginalSixOffAffine
import D5ActualCompletedFullSectionPrincipalBaseChange
import D5ActualOriginalOffSectionAffineCoordinates

/-! Exact dy,dz lower sections over the independently published
original model, after a genuine two-stage native base change. Each
map is literally the verified native section followed by that
published comparison, with both arrows to the same affine target. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedIndependentOff
open HigherReconstruction.D5ActualAffine
open HigherReconstruction.D5Contact.Formal.Geometry
open HROriginalPublishedIndependentArc HROriginalPublishedIndependentCompleted
open HROriginalSixOffAffine HROriginalKMSixCompletedGlued HROriginalKMSixCompletedContraction
open HROriginalKMPrincipalRingScheme
universe u

private theorem relabel_source_iso {T X X' B : Scheme.{u}}
    {s : T ⟶ X} {p : X ⟶ B} {q : T ⟶ B}
    (h : IsPullback s (𝟙 T) p q) (e : X ≅ X')
    (p' : X' ⟶ B) (he : e.hom ≫ p' = p) :
    IsPullback (s ≫ e.hom) (𝟙 T) p' q := by
  refine h.of_iso (Iso.refl _) e (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp only [Iso.refl_hom, Category.id_comp]
  · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
  · simp only [Iso.refl_hom, Category.comp_id, he]
  · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]

variable {K : Type u} [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem publishedIndependentOriginalArcDy_cartesian :
    IsPullback ((originalSixArcOffDyLift c i hi) ≫ (nativeToPublishedIndependentArc K c i hi).hom) (𝟙 _)
      (publishedIndependentArcContraction K c i hi) (exactPrincipalSpec (offSectionDy c)) :=
  relabel_source_iso (originalSixArcOffDy_isPullback c i hi) (nativeToPublishedIndependentArc K c i hi) _
    (nativeToPublishedIndependentArc_reads_contraction K c i hi)

theorem publishedIndependentOriginalArcDz_cartesian :
    IsPullback ((originalSixArcOffDzLift c i hi) ≫ (nativeToPublishedIndependentArc K c i hi).hom) (𝟙 _)
      (publishedIndependentArcContraction K c i hi) (exactPrincipalSpec (offSectionDz c)) :=
  relabel_source_iso (originalSixArcOffDz_isPullback c i hi) (nativeToPublishedIndependentArc K c i hi) _
    (nativeToPublishedIndependentArc_reads_contraction K c i hi)

theorem publishedIndependentCompleted_off_original_principal (a : Surface c)
    (s : Spec (CommRingCat.of (Localization.Away a)) ⟶ HROriginalKMSixArcGlued.originalSixArcGlued K c)
    (old : IsPullback s (𝟙 _) (HROriginalKMSixArcContraction.originalSixArcContraction K c i hi)
      (exactPrincipalSpec a)) :
    ∃ k : Spec (CommRingCat.of (Localization.Away (morphism c a))) ⟶ publishedIndependentCompleted K c i hi,
      IsPullback k (𝟙 _) (publishedIndependentCompletedContraction K c i hi)
        (exactPrincipalSpec (morphism c a)) := by
  obtain ⟨k, _, hk⟩ := nativeD5Completed_fullSection_on_actual_principal K c i hi a s old
  refine ⟨k ≫ (nativeToPublishedIndependentCompleted K c i hi).hom, ?_⟩
  exact relabel_source_iso hk (nativeToPublishedIndependentCompleted K c i hi) _
    (nativeToPublishedIndependentCompleted_reads_contraction K c i hi)

theorem publishedIndependentCompletedDy_cartesian :
    ∃ k : Spec (CommRingCat.of (Localization.Away (Local.dy c))) ⟶ publishedIndependentCompleted K c i hi,
      IsPullback k (𝟙 _) (publishedIndependentCompletedContraction K c i hi)
        (exactPrincipalSpec (Local.dy c)) := by
  have h := publishedIndependentCompleted_off_original_principal c i hi (offSectionDy c)
    (originalSixArcOffDyLift c i hi) (originalSixArcOffDy_isPullback c i hi)
  rw [morphism_offSectionDy c] at h
  exact h

theorem publishedIndependentCompletedDz_cartesian :
    ∃ k : Spec (CommRingCat.of (Localization.Away (Local.dz c))) ⟶ publishedIndependentCompleted K c i hi,
      IsPullback k (𝟙 _) (publishedIndependentCompletedContraction K c i hi)
        (exactPrincipalSpec (Local.dz c)) := by
  have h := publishedIndependentCompleted_off_original_principal c i hi (offSectionDz c)
    (originalSixArcOffDzLift c i hi) (originalSixArcOffDz_isPullback c i hi)
  rw [morphism_offSectionDz c] at h
  exact h

#print axioms publishedIndependentOriginalArcDy_cartesian
#print axioms publishedIndependentOriginalArcDz_cartesian
#print axioms publishedIndependentCompleted_off_original_principal
#print axioms publishedIndependentCompletedDy_cartesian
#print axioms publishedIndependentCompletedDz_cartesian
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedIndependentOff
