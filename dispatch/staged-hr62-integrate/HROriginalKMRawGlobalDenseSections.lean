import HROriginalKMRawDenseNativePullback

/-! The single original dense read detects global sections in the
glued target, proved on the actual 32-chart cover and its original
schematically dense affine reads. -/
open AlgebraicGeometry CategoryTheory TopologicalSpace
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMRawGlobalDenseSections

open HROriginalSecondSixthGlue HROriginalKMRawOriginalCoversSix HROriginalKMRawAllNativeGlue
open HROriginalKMRawWholeDenseAgreement HROriginalKMRawDenseNativePullback
universe u
variable (K : Type u) [Field K] [CharZero K]

private theorem originalSixDense_read_section (s : Bool) (f : Fin 4 → Bool)
    (x : Γ(literalSixChartScheme K, ⊤)) :
    (originalRawFrameDenseToClosure K s f).appTop ((actualRawFrameIntoSix K s f).appTop x) =
      (originalSixDenseLanding K).appTop x := by
  have h : (actualRawFrameIntoSix K s f).appTop ≫ (originalRawFrameDenseToClosure K s f).appTop =
      (originalSixDenseLanding K).appTop := by
    rw [← Scheme.comp_appTop, actualRawFrameIntoSix_reads_dense]
  exact DFunLike.congr_fun (CommRingCat.hom_ext_iff.mp h) x

theorem originalSixDense_appTop_injective :
    Function.Injective (originalSixDenseLanding K).appTop := by
  intro a b hab
  refine TopCat.Presheaf.section_ext (literalSixChartScheme K).sheaf ⊤ _ _ ?_
  intro x _
  obtain ⟨s, f, y, hy⟩ := actualRawFrames_jointly_cover K x
  subst x
  let j := actualRawFrameIntoSix K s f
  letI : IsOpenImmersion j := actualRawFrameIntoSix_open K s f
  letI : IsIso (j.stalkMap y) := LocallyRingedSpace.IsOpenImmersion.stalk_iso j.toLRSHom y
  have hreads : j.appTop a = j.appTop b := by
    apply originalRawFrameDenseToClosure_appTop_injective K s f
    rw [originalSixDense_read_section K s f a, originalSixDense_read_section K s f b]
    exact hab
  apply (ConcreteCategory.bijective_of_isIso (C := CommRingCat) (j.stalkMap y)).1
  rw [Scheme.stalkMap_germ_apply j ⊤ y trivial, Scheme.stalkMap_germ_apply j ⊤ y trivial, hreads]

#print axioms originalSixDense_appTop_injective
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMRawGlobalDenseSections
