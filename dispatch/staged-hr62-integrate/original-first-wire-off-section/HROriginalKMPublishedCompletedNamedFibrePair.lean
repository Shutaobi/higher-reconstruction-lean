import HROriginalKMPublishedCompletedNamedFibreCover
import HROriginalKMOriginalFieldFibrePairs
import HROriginalKMOriginalFieldFibreMapCompleted
import HROriginalKMExactFibrePair
import HROriginalKMSixCompletedPairSwap

/-! The actual original pair ring on the field fibre is the overlap
inside the already constructed published completed fibre. Neither
projection is a nominal alternative to the original one. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
open GenericDoubleRoot Weyl Singular
open HROriginalChartFieldFibre HROriginalKMPrincipalRingScheme
open HROriginalPublishedIndependentCompleted HROriginalPublishedCompletedSixAtlas
open HROriginalKMSixCompletedContraction HROriginalKMSixCompletedGlueTriple HROriginalKMSixArcPairPrincipal
open HROriginalKMSixChartSurfaceRingDiagram HROriginalKMSixCompletedPairPrincipal
open HROriginalKMSixCompletedPairSwap HROriginalKMOriginalArcChartCompletedRings HROriginalKMOriginalArcChartFunctor
open HROriginalKMOriginalFieldFibrePairs HigherReconstruction.HROriginalKMExactFibrePair
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)
variable {F : Type u} [Field F] (ρ : Local.BaseRing c →+* F) (a b : Option (Fin 5))

abbrev publishedCompletedNamedFibrePair : Scheme.{u} :=
  Spec (CommRingCat.of (originalSixFieldPair K c i hi ρ a b))

def publishedCompletedNamedFibrePairFst :
    publishedCompletedNamedFibrePair K c i hi ρ a b ⟶ publishedCompletedNamedFibreChart K c i hi ρ a :=
  exactSpecMap (originalSixFieldPairFst K c i hi ρ a b)

def publishedCompletedNamedFibrePairSnd :
    publishedCompletedNamedFibrePair K c i hi ρ a b ⟶ publishedCompletedNamedFibreChart K c i hi ρ b :=
  exactSpecMap (originalSixFieldPairSnd K c i hi ρ a b)

private theorem completedSixSnd_eq :
    completedSixT K c i hi a b ≫ completedSixF K c i hi b a =
      exactSpecMap (originalSixCompletedPairSndMap K c a b i hi) := by
  rw [completedSixT, completedSixF, exactSpecMap, exactSpecMap, exactSpecMap,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp, originalSixCompletedPairSwapMap_reads]

private theorem completedSixPair_reads_target :
    (completedSixF K c i hi a b ≫ publishedCompletedSixIncl K c i hi a) ≫
      publishedIndependentCompletedContraction K c i hi =
      exactSpecMap (completedTargetToSecondArcTensor c (originalSixSurfacePair K a b) i hi) := by
  rw [Category.assoc, publishedCompletedSixIncl_reads_contraction]
  change exactSpecMap (originalSixCompletedPairFstMap K c a b i hi) ≫
    exactSpecMap (completedTargetToSecondArcTensor c (originalSixSurfaceWhole K a) i hi) = _
  rw [exactSpecMap, exactSpecMap, exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have h : (originalSixCompletedPairFstMap K c a b i hi).comp
      (completedTargetToSecondArcTensor c (originalSixSurfaceWhole K a) i hi) =
      completedTargetToSecondArcTensor c (originalSixSurfacePair K a b) i hi :=
    RingHom.ext (originalChart_secondArcMap_reads_completed_target c
      (originalSixSurfaceWhole K a) (originalSixSurfacePair K a b) (originalSixPairFstRing K a b).hom rfl i hi)
  rw [h]

private theorem namedFibrePairFst_reads_field :
    publishedCompletedNamedFibrePairFst K c i hi ρ a b ≫ publishedCompletedNamedFibreChart_toField K c i hi ρ a =
      exactSpecMap (originalChartFieldFibre_scalar c (originalSixSurfacePair K a b) i hi ρ) := by
  change exactSpecMap (originalSixFieldPairFst K c i hi ρ a b) ≫
    exactSpecMap (originalChartFieldFibre_scalar c (originalSixSurfaceWhole K a) i hi ρ) = _
  have he : (originalSixFieldPairFst K c i hi ρ a b).comp
      (originalChartFieldFibre_scalar c (originalSixSurfaceWhole K a) i hi ρ) =
      originalChartFieldFibre_scalar c (originalSixSurfacePair K a b) i hi ρ :=
    RingHom.ext (originalChartFieldFibreMap_scalar c (originalSixSurfaceWhole K a)
      (originalSixSurfacePair K a b) (originalSixPairFstRing K a b).hom rfl i hi ρ)
  rw [exactSpecMap, exactSpecMap, exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, he]

private theorem namedFibrePairSnd_reads_field :
    publishedCompletedNamedFibrePairSnd K c i hi ρ a b ≫ publishedCompletedNamedFibreChart_toField K c i hi ρ b =
      exactSpecMap (originalChartFieldFibre_scalar c (originalSixSurfacePair K a b) i hi ρ) := by
  change exactSpecMap (originalSixFieldPairSnd K c i hi ρ a b) ≫
    exactSpecMap (originalChartFieldFibre_scalar c (originalSixSurfaceWhole K b) i hi ρ) = _
  have he : (originalSixFieldPairSnd K c i hi ρ a b).comp
      (originalChartFieldFibre_scalar c (originalSixSurfaceWhole K b) i hi ρ) =
      originalChartFieldFibre_scalar c (originalSixSurfacePair K a b) i hi ρ :=
    RingHom.ext (originalChartFieldFibreMap_scalar c (originalSixSurfaceWhole K b)
      (originalSixSurfacePair K a b) (originalSixPairSndRing K a b).hom (originalSixSurfacePair_snd K a b) i hi ρ)
  rw [exactSpecMap, exactSpecMap, exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, he]

private def publishedCompletedNamedFibrePairData :
    Data (completedSixChart K c i hi a) (completedSixChart K c i hi b) (completedSixPair K c i hi a b)
      (publishedIndependentCompleted K c i hi) (Spec (CommRingCat.of (Local.BaseRing c))) (Spec (CommRingCat.of F))
      (publishedCompletedNamedFibreChart K c i hi ρ a) (publishedCompletedNamedFibreChart K c i hi ρ b)
      (publishedCompletedNamedFibrePair K c i hi ρ a b) (publishedCompletedFieldFibre K c i hi ρ) where
  jA := publishedCompletedSixIncl K c i hi a
  jB := publishedCompletedSixIncl K c i hi b
  l := completedSixF K c i hi a b
  r := completedSixT K c i hi a b ≫ completedSixF K c i hi b a
  π := publishedIndependentCompletedContraction K c i hi
  ρ := exactSpecMap ρ
  aA := publishedCompletedNamedFibreChart_toCompleted K c i hi ρ a
  bB := publishedCompletedNamedFibreChart_toCompleted K c i hi ρ b
  pP := originalChartFieldFibre_toCompleted c (originalSixSurfacePair K a b) i hi ρ
  xX := publishedCompletedFieldFibre_toGraph K c i hi ρ
  aT := publishedCompletedNamedFibreChart_toField K c i hi ρ a
  bT := publishedCompletedNamedFibreChart_toField K c i hi ρ b
  pT := exactSpecMap (originalChartFieldFibre_scalar c (originalSixSurfacePair K a b) i hi ρ)
  xT := publishedCompletedFieldFibre_toField K c i hi ρ
  iA := publishedCompletedNamedFibreChartIncl K c i hi ρ a
  iB := publishedCompletedNamedFibreChartIncl K c i hi ρ b
  l' := publishedCompletedNamedFibrePairFst K c i hi ρ a b
  r' := publishedCompletedNamedFibrePairSnd K c i hi ρ a b
  oldPair := publishedCompletedSixPair_pullback K c i hi a b
  full := publishedCompletedFieldFibre_isPullback K c i hi ρ
  aFibre := publishedCompletedNamedFibreChart_local_isPullback K c i hi ρ a
  bFibre := publishedCompletedNamedFibreChart_local_isPullback K c i hi ρ b
  pairFibre := by
    rw [completedSixPair_reads_target K c i hi a b]
    exact originalChartFieldFibre_completed_isPullback c (originalSixSurfacePair K a b) i hi ρ
  reads_aX := (publishedCompletedNamedFibreChart_isPullback K c i hi ρ a).w
  reads_bX := (publishedCompletedNamedFibreChart_isPullback K c i hi ρ b).w
  reads_aT := publishedCompletedNamedFibreChartIncl_reads_field K c i hi ρ a
  reads_bT := publishedCompletedNamedFibreChartIncl_reads_field K c i hi ρ b
  reads_lA := originalChartFieldFibreMap_toCompleted c (originalSixSurfaceWhole K a) (originalSixSurfacePair K a b)
      (originalSixPairFstRing K a b).hom rfl i hi ρ
  reads_rB := by
    rw [completedSixSnd_eq K c i hi a b]
    exact originalChartFieldFibreMap_toCompleted c (originalSixSurfaceWhole K b) (originalSixSurfacePair K a b)
      (originalSixPairSndRing K a b).hom (originalSixSurfacePair_snd K a b) i hi ρ
  reads_lT := namedFibrePairFst_reads_field K c i hi ρ a b
  reads_rT := namedFibrePairSnd_reads_field K c i hi ρ a b

theorem publishedCompletedNamedFibrePair_isPullback :
    IsPullback (publishedCompletedNamedFibrePairFst K c i hi ρ a b)
      (publishedCompletedNamedFibrePairSnd K c i hi ρ a b)
      (publishedCompletedNamedFibreChartIncl K c i hi ρ a) (publishedCompletedNamedFibreChartIncl K c i hi ρ b) :=
  (publishedCompletedNamedFibrePairData K c i hi ρ a b).isPullback

#print axioms publishedCompletedNamedFibrePair_isPullback
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
