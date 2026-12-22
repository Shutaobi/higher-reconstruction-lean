import HROriginalKMOriginalVGraphNamedPairNative
import HROriginalKMSecondVAtlasGlue

/-!
The five named pivot model and the independently glued original
sixteen standard-frame graph are isomorphic through the same actual
charts. The proof uses the genuine two covers, verified exact pair
maps, and native gluing, with no assumption that the schemes agree.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalKMOriginalVGraphNamedComparison

open W4Universal UniversalResidual
open HROriginalSecondVAtlasPairs HROriginalSecondVAtlasGlue
open HROriginalKMOriginalVGraphNativeGlue HROriginalKMOriginalVGraphNamedCover HROriginalKMOriginalVGraphNamedPairNative
universe u
variable (K : Type u) [Field K] [CharZero K]

attribute [local instance] namedGraphIncl_open

private theorem namedGraphCovers_glue_into_five (i j : Fin 5) :
    pullback.fst (namedGraphIncl K i) (namedGraphIncl K j) ≫ vOriginalIncl K i =
      pullback.snd (namedGraphIncl K i) (namedGraphIncl K j) ≫ vOriginalIncl K j := by
  let h := actualNamedGraphPairPullback K i j
  rw [← cancel_epi h.isoPullback.hom]
  simp only [← Category.assoc, h.isoPullback_hom_fst, h.isoPullback_hom_snd]
  rw [Category.assoc]
  exact ((vOriginalGlueData K).glue_condition (ULift.up i) (ULift.up j)).symm

def originalSixteenToFive : literalVGraph K ⟶ vOriginalGlued K :=
  (namedGraphOpenCover K).glueMorphisms (vOriginalIncl K) (namedGraphCovers_glue_into_five K)

theorem originalSixteenToFive_reads (i : Fin 5) :
    namedGraphIncl K i ≫ originalSixteenToFive K = vOriginalIncl K i :=
  (namedGraphOpenCover K).ι_glueMorphisms _ _ i

def originalFiveToSixteen : vOriginalGlued K ⟶ literalVGraph K := by
  fapply Multicoequalizer.desc
  · exact fun i => namedGraphIncl K i.down
  rintro ⟨⟨i⟩, ⟨j⟩⟩
  exact (actualNamedGraphPairPullback K i j).w

theorem originalFiveToSixteen_reads (i : Fin 5) :
    vOriginalIncl K i ≫ originalFiveToSixteen K = namedGraphIncl K i := by
  rw [vOriginalIncl, originalFiveToSixteen]
  apply Multicoequalizer.π_desc

def originalFiveSixteenIso : vOriginalGlued K ≅ literalVGraph K where
  hom := originalFiveToSixteen K
  inv := originalSixteenToFive K
  hom_inv_id := by
    apply (vOriginalGlueData K).openCover.hom_ext
    intro i
    change vOriginalIncl K i.down ≫ (originalFiveToSixteen K ≫ originalSixteenToFive K) =
      vOriginalIncl K i.down ≫ 𝟙 _
    rw [← Category.assoc, originalFiveToSixteen_reads, originalSixteenToFive_reads, Category.comp_id]
  inv_hom_id := by
    apply (namedGraphOpenCover K).hom_ext
    intro i
    change namedGraphIncl K i ≫ (originalSixteenToFive K ≫ originalFiveToSixteen K) =
      namedGraphIncl K i ≫ 𝟙 _
    rw [← Category.assoc, originalSixteenToFive_reads, originalFiveToSixteen_reads, Category.comp_id]

#print axioms originalSixteenToFive_reads
#print axioms originalFiveToSixteen_reads
#print axioms originalFiveSixteenIso

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalKMOriginalVGraphNamedComparison
