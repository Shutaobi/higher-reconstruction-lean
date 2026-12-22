import HROriginalKMOriginalArcChartFunctor

/-! Composition and identity for the *actual* two native ring lifts.
Both laws inspect the prescribed inputs via the checked categorical
ring pushouts, including the second affine contraction target. -/

open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalArcChartFunctorLaws

open GenericDoubleRoot Weyl Singular
open HROriginalKMOriginalArcChartFunctor HROriginalKMOriginalArcChartCompletedRings HROriginalKMOriginalArcTensorPushouts
universe u
variable {K : Type u} [Field K]
variable (c : K)
variable {E F G W : Type u} [CommRing E] [CommRing F] [CommRing G] [CommRing W]
variable (q : KMOverlap.UniversalSixth.HROriginalWireBase.Surface K →+* E)
variable (q' : KMOverlap.UniversalSixth.HROriginalWireBase.Surface K →+* F)
variable (q'' : KMOverlap.UniversalSixth.HROriginalWireBase.Surface K →+* G)

theorem firstArcMap_hom_ext (f g : firstArcTensor c q →+* W)
    (h₀ : f.comp (diskToFirstArcTensor c q) = g.comp (diskToFirstArcTensor c q))
    (h₁ : f.comp (chartToFirstArcTensor c q) = g.comp (chartToFirstArcTensor c q)) : f = g :=
  congrArg (fun v => v.hom) ((originalChart_arc_ring_pushout c q).hom_ext
     (congrArg CommRingCat.ofHom h₀) (congrArg CommRingCat.ofHom h₁))

private theorem identity_is_over : (RingHom.id E).comp q = q := by
  apply RingHom.ext
  intro a
  rfl

theorem firstArcMap_id :
    originalChart_firstArcMap c q q (RingHom.id E) (identity_is_over q) = RingHom.id _ := by
  apply firstArcMap_hom_ext c q
  · apply RingHom.ext
    intro x
    exact originalChart_firstArcMap_reads_base c q q (RingHom.id E) (identity_is_over q) x
  · apply RingHom.ext
    intro x
    exact originalChart_firstArcMap_reads_chart c q q (RingHom.id E) (identity_is_over q) x

variable (a : E →+* F) (b : F →+* G) (ha : a.comp q = q') (hb : b.comp q' = q'')

include ha hb in
theorem composeChartOver : (b.comp a).comp q = q'' := by
  rw [RingHom.comp_assoc, ha, hb]

theorem firstArcMap_comp :
    (originalChart_firstArcMap c q' q'' b hb).comp (originalChart_firstArcMap c q q' a ha) =
      originalChart_firstArcMap c q q'' (b.comp a) (composeChartOver q q' q'' a b ha hb) := by
  apply firstArcMap_hom_ext c q
  · apply RingHom.ext
    intro x
    change originalChart_firstArcMap c q' q'' b hb
      (originalChart_firstArcMap c q q' a ha (diskToFirstArcTensor c q x)) =
        originalChart_firstArcMap c q q'' (b.comp a) (composeChartOver q q' q'' a b ha hb) (diskToFirstArcTensor c q x)
    simp only [originalChart_firstArcMap_reads_base]
  · apply RingHom.ext
    intro x
    change originalChart_firstArcMap c q' q'' b hb
      (originalChart_firstArcMap c q q' a ha (chartToFirstArcTensor c q x)) =
        originalChart_firstArcMap c q q'' (b.comp a) (composeChartOver q q' q'' a b ha hb) (chartToFirstArcTensor c q x)
    simp only [originalChart_firstArcMap_reads_chart, RingHom.comp_apply]

variable [CharZero K]
variable (i : K) (hi : i ^ 2 = -1)

theorem secondArcMap_hom_ext (f g : secondCompletedArcTensor c q i hi →+* W)
    (h₀ : f.comp (completedTargetToSecondArcTensor c q i hi) = g.comp (completedTargetToSecondArcTensor c q i hi))
    (h₁ : f.comp (firstArcToSecondArcTensor c q i hi) = g.comp (firstArcToSecondArcTensor c q i hi)) : f = g :=
  congrArg (fun v => v.hom) ((originalChart_completion_ring_pushout c q i hi).hom_ext
    (congrArg CommRingCat.ofHom h₀) (congrArg CommRingCat.ofHom h₁))

theorem secondArcMap_id :
    originalChart_secondArcMap c q q (RingHom.id E) (identity_is_over q) i hi = RingHom.id _ := by
  apply secondArcMap_hom_ext c q i hi
  · apply RingHom.ext
    intro x
    exact originalChart_secondArcMap_reads_completed_target c q q (RingHom.id E) (identity_is_over q) i hi x
  · apply RingHom.ext
    intro x
    change originalChart_secondArcMap c q q (RingHom.id E) (identity_is_over q) i hi
        (firstArcToSecondArcTensor c q i hi x) = firstArcToSecondArcTensor c q i hi x
    rw [originalChart_secondArcMap_reads_first_chart, firstArcMap_id]
    rfl

theorem secondArcMap_comp :
    (originalChart_secondArcMap c q' q'' b hb i hi).comp (originalChart_secondArcMap c q q' a ha i hi) =
      originalChart_secondArcMap c q q'' (b.comp a) (composeChartOver q q' q'' a b ha hb) i hi := by
  apply secondArcMap_hom_ext c q i hi
  · apply RingHom.ext
    intro x
    change originalChart_secondArcMap c q' q'' b hb i hi
      (originalChart_secondArcMap c q q' a ha i hi (completedTargetToSecondArcTensor c q i hi x)) =
        originalChart_secondArcMap c q q'' (b.comp a) (composeChartOver q q' q'' a b ha hb) i hi
          (completedTargetToSecondArcTensor c q i hi x)
    simp only [originalChart_secondArcMap_reads_completed_target]
  · apply RingHom.ext
    intro x
    change originalChart_secondArcMap c q' q'' b hb i hi
      (originalChart_secondArcMap c q q' a ha i hi (firstArcToSecondArcTensor c q i hi x)) =
        originalChart_secondArcMap c q q'' (b.comp a) (composeChartOver q q' q'' a b ha hb) i hi
          (firstArcToSecondArcTensor c q i hi x)
    simp only [originalChart_secondArcMap_reads_first_chart]
    exact congrArg (firstArcToSecondArcTensor c q'' i hi)
      (DFunLike.congr_fun (firstArcMap_comp c q q' q'' a b ha hb) x)

#print axioms firstArcMap_hom_ext
#print axioms firstArcMap_id
#print axioms firstArcMap_comp
#print axioms secondArcMap_hom_ext
#print axioms secondArcMap_id
#print axioms secondArcMap_comp

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalArcChartFunctorLaws
