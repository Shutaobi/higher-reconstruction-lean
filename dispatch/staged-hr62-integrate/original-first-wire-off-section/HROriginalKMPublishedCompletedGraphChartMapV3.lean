import HROriginalKMPublishedCompletedGraphIntoAmbient
import HROriginalKMPublishedCompletedRawFiveCartesian
import HROriginalKMPublishedRawFrameCompletedAtlas
import HROriginalKMIndependentOldRawCartesian

/-! Compatibility of the actual completed graph map with each of the
32 original projective-frame charts. The old ambient read and completed
base read force the same morphism; the standard affine map is the
actual certified surjection, not one selected afterward. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbient
open HROriginalRawFiveGenerators HROriginalRawAmbientFiveFactor HROriginalRawAmbientFiveEquiv
open HROriginalKMIndependentOldRawAtlas HROriginalKMRawAllExactPullbacks
open HROriginalPublishedIndependentCompleted HROriginalPublishedCompletedOverPolynomial
open HROriginalPublishedRawFrameCompletedSpec HROriginalPublishedRawFrameCompletedAtlas
open HROriginalKMOriginalRawGraphGlobalClosed HROriginalKMOriginalRawAmbientGlue
open HROriginalKMPrincipalRingScheme HROriginalKMMarkedAffineProduct
open HROriginalKMOriginalArcChartCompletedRings
open W4Universal UniversalResidual RawProjectiveMixedSwitch
open GenericDoubleRoot Weyl Singular
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

local instance completedGraphMapWhole : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance completedGraphMapDense : CommRing (OldVDenseU K) :=
  inferInstanceAs (CommRing (Localization.Away (gCoeff K (MvPolynomial.X none))))
local instance completedGraphMapCut (a : OriginalPublishedFrameIndex) : CommRing (OriginalRawFrameClosureRing K a.1 a.2) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K a.1 a.2))

theorem publishedOldRawIntoMarkedAffine (a : OriginalPublishedFrameIndex) :
    publishedOldRawGraphIntoMarkedAffine K a =
      originalRawFrameClosureInclusion K a.1 a.2 ≫ (rawAmbientAffineProductIso K).hom := by
  let Q : CommRingCat.of (FirstOriginalReciprocalRawFour K) ⟶ CommRingCat.of (OriginalRawFrameClosureRing K a.1 a.2) :=
    CommRingCat.ofHom (rawOriginalQuotientRead K a)
  let E : CommRingCat.of (MvPolynomial P1Slot (HROriginalWireBase.Raw K)) ⟶ CommRingCat.of (FirstOriginalReciprocalRawFour K) :=
    CommRingCat.ofHom (originalRawAmbientMarkedFiveEquiv K).toRingHom
  have h : E ≫ Q = rawOldChartReadCat K a := by
    apply CommRingCat.hom_ext
    exact (rawOriginalOldFiveRead_polynomial K a).symm
  change Spec.map (rawOldChartReadCat K a) = Spec.map Q ≫ Spec.map E
  rw [← Spec.map_comp, h]

theorem publishedOldMarkedAffineToRaw (a : OriginalPublishedFrameIndex) :
    publishedOldRawGraphIntoMarkedAffine K a ≫ (rawAmbientAffineProductIso K).inv =
      originalRawFrameClosureInclusion K a.1 a.2 := by
  rw [publishedOldRawIntoMarkedAffine, Category.assoc, Iso.hom_inv_id, Category.comp_id]

theorem publishedCompletedChart_map_reads_base (a : OriginalPublishedFrameIndex) :
    publishedRawCompletedChartIntoMarkedAffine K c i hi a ≫ markedAffineToBase (Local.BaseRing c) P1Slot =
      publishedRawFrameCompletedToTarget K c i hi a := by
  have h : (rawOriginalCompletedFiveRead K c i hi a).comp MvPolynomial.C =
      completedTargetToSecondArcTensor c (publishedRawFrameWireScalar K a) i hi := by
    apply RingHom.ext
    intro t
    exact rawOriginalCompletedFiveRead_C K c i hi a t
  simp only [publishedRawCompletedChartIntoMarkedAffine, markedAffineToBase, publishedRawFrameCompletedToTarget,
    exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h]

theorem publishedCompletedChart_local_ambient_cartesian (a : OriginalPublishedFrameIndex) :
    IsPullback (publishedRawCompletedChartIntoMarkedAffine K c i hi a) (publishedRawFrameCompletedToOld K c i hi a)
      (completedAmbientLocalToOld K c i hi) (originalRawFrameClosureInclusion K a.1 a.2) := by
  have h := publishedRawCompletedChartIntoMarkedAffine_cartesian K c i hi a
  refine h.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (rawAmbientAffineProductIso K).symm ?_ ?_ ?_ ?_
  · simp
  · simp
  · simp only [completedAmbientLocalToOld, Iso.refl_hom, Iso.symm_hom, Category.id_comp]
    rfl
  · simp only [Iso.refl_hom, Iso.symm_hom, Category.id_comp, publishedOldMarkedAffineToRaw]

theorem publishedCompletedChart_global_ambient_reads (a : OriginalPublishedFrameIndex) :
    publishedRawFrameCompletedIncl K c i hi a ≫ publishedCompletedIntoAmbient K c i hi =
      publishedRawCompletedChartIntoMarkedAffine K c i hi a ≫ completedOriginalAmbientIncl K c i hi a := by
  apply (completedOriginalAmbient_isPullback K c i hi).hom_ext
  · have hOld := (publishedRawFrameCompleted_inverse_image K c i hi a).w
    change publishedRawFrameCompletedIncl K c i hi a ≫ publishedIndependentCompletedForgetToOld K c i hi =
      publishedRawFrameCompletedToOld K c i hi a ≫ independentOldRawChartIncl K a at hOld
    have h := (independentOldRawChart_cartesian K a).w
    change independentOldRawChartIncl K a ≫ independentOldRawInAmbient K =
      originalRawFrameClosureInclusion K a.1 a.2 ≫ (literalOriginalAmbientOpenCover K).f a at h
    calc
      _ = (publishedRawFrameCompletedIncl K c i hi a ≫ publishedIndependentCompletedForgetToOld K c i hi) ≫
            independentOldRawInAmbient K := by simp only [Category.assoc, publishedCompletedIntoAmbient_reads_old]
      _ = (publishedRawFrameCompletedToOld K c i hi a ≫ independentOldRawChartIncl K a) ≫
            independentOldRawInAmbient K := by rw [hOld]
      _ = (publishedRawFrameCompletedToOld K c i hi a ≫ originalRawFrameClosureInclusion K a.1 a.2) ≫
            (literalOriginalAmbientOpenCover K).f a := by rw [Category.assoc, h, ← Category.assoc]
      _ = (publishedRawCompletedChartIntoMarkedAffine K c i hi a ≫ completedAmbientLocalToOld K c i hi) ≫
            (literalOriginalAmbientOpenCover K).f a := by rw [(publishedCompletedChart_local_ambient_cartesian K c i hi a).w]
      _ = _ := by simp only [Category.assoc, completedOriginalAmbientIncl_reads_old]
  · simp only [Category.assoc, publishedCompletedIntoAmbient_reads_target, publishedRawFrameCompletedIncl_reads_target,
      completedOriginalAmbientIncl_reads_base, publishedCompletedChart_map_reads_base]

#print axioms publishedOldRawIntoMarkedAffine
#print axioms publishedCompletedChart_map_reads_base
#print axioms publishedCompletedChart_local_ambient_cartesian
#print axioms publishedCompletedChart_global_ambient_reads

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbient
