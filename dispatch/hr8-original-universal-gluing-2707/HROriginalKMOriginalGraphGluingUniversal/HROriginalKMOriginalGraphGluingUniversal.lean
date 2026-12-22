import HROriginalKMRawAllExactPullbacks

/-! The same six-chart scheme represents the gluing of the original
32 raw affine graph kernels, along the literal (not substituted)
projective transition legs. The universal property is in Scheme,
for arbitrary targets, with a precise chart restriction equation. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalGraphGluingUniversal

open HROriginalSecondSixthGlue HROriginalKMRawOriginalCoversSix HROriginalKMRawAllExactPullbacks
universe u
variable (K : Type u) [Field K] [CharZero K]
variable {Z : Scheme.{u}}
variable (m : ∀ a : OriginalPublishedFrameIndex, originalRawFrameClosureSpec K a.1 a.2 ⟶ Z)
variable (hm : ∀ a b : OriginalPublishedFrameIndex,
  originalPublishedRawPair_left K a.1 b.1 a.2 b.2 ≫ m a =
    originalPublishedRawPair_right K a.1 b.1 a.2 b.2 ≫ m b)

attribute [local instance] actualRawFrameIntoSix_open

include hm in
private theorem originalGraph_morphisms_native_compat (a b : OriginalPublishedFrameIndex) :
    pullback.fst (actualRawFrameIntoSix K a.1 a.2) (actualRawFrameIntoSix K b.1 b.2) ≫ m a =
    pullback.snd (actualRawFrameIntoSix K a.1 a.2) (actualRawFrameIntoSix K b.1 b.2) ≫ m b := by
  let e := originalPublishedRawPair_nativeIso K a b
  apply (cancel_epi e.hom).mp
  rw [← Category.assoc, ← Category.assoc]
  change ((originalPublishedRawPair_nativeIso K a b).hom ≫ _) ≫ _ =
    ((originalPublishedRawPair_nativeIso K a b).hom ≫ _) ≫ _
  rw [originalPublishedRawPair_nativeIso_left, originalPublishedRawPair_nativeIso_right]
  exact hm a b

def originalGraphGlueHom : literalSixChartScheme K ⟶ Z :=
  (actualRawFramesCoverSix K).glueMorphisms m (originalGraph_morphisms_native_compat K m hm)

theorem originalGraphGlueHom_reads (a : OriginalPublishedFrameIndex) :
    actualRawFrameIntoSix K a.1 a.2 ≫ originalGraphGlueHom K m hm = m a :=
  (actualRawFramesCoverSix K).ι_glueMorphisms m (originalGraph_morphisms_native_compat K m hm) a

theorem originalGraphGlueHom_unique (g : literalSixChartScheme K ⟶ Z)
    (hg : ∀ a : OriginalPublishedFrameIndex, actualRawFrameIntoSix K a.1 a.2 ≫ g = m a) :
    g = originalGraphGlueHom K m hm := by
  apply (actualRawFramesCoverSix K).hom_ext
  intro a
  change actualRawFrameIntoSix K a.1 a.2 ≫ g =
    actualRawFrameIntoSix K a.1 a.2 ≫ originalGraphGlueHom K m hm
  rw [hg, originalGraphGlueHom_reads]

include hm in
theorem originalGraphGlueHom_universal :
    ∃! g : literalSixChartScheme K ⟶ Z,
      ∀ a : OriginalPublishedFrameIndex, actualRawFrameIntoSix K a.1 a.2 ≫ g = m a :=
  ⟨originalGraphGlueHom K m hm, originalGraphGlueHom_reads K m hm, originalGraphGlueHom_unique K m hm⟩

#print axioms originalGraphGlueHom_reads
#print axioms originalGraphGlueHom_unique
#print axioms originalGraphGlueHom_universal

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalGraphGluingUniversal
