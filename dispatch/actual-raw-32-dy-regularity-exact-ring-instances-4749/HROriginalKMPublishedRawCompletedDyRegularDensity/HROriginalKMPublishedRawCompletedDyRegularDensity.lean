import HROriginalKMPublishedCompletedActualDyStalkRegular
import HROriginalKMPublishedRawCompletedDenseKernel
import HROriginalKMPublishedRawOldKernelFromDense

/-! On each true original raw completed frame the same dy is regular,
because its germs on the chosen completed source are regular. This
gives the literal dense ideal comparison without the previous
reducedness / regularity trust cut. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbient
open GenericDoubleRoot Weyl Singular
open HROriginalRawFiveGenerators HROriginalKMRawAllExactPullbacks
open HROriginalPublishedRawFrameCompletedAtlas HROriginalPublishedRawFrameCompletedSpec
open HROriginalPublishedIndependentCompleted HROriginalPublishedOffDensity
open HROriginalKMOriginalArcChartCompletedRings
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMSchemeStalkMultiplication
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMRegularScalarLocalizations
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)
attribute [local instance] oldKernelAmbientRing oldKernelDenseRing oldKernelCutRing

theorem publishedRawCompletedDyDen_global_read (a : OriginalPublishedFrameIndex) :
    (publishedRawFrameCompletedIncl K c i hi a).appTop.hom (originalPublishedCompletedGlobalDy K c i hi) =
      (Scheme.ΓSpecIso (CommRingCat.of (originalCompletedFiveChartRing K c i hi a))).inv.hom
        (publishedRawCompletedDyDen K c i hi a) := by
  rw [publishedRawCompletedDyDen, rawOriginalCompletedFiveRead_C]
  exact global_affine_scalar_pullback (publishedIndependentCompletedContraction K c i hi)
    (publishedRawFrameCompletedIncl K c i hi a)
    (CommRingCat.ofHom (completedTargetToSecondArcTensor c (publishedRawFrameWireScalar K a) i hi))
    (publishedRawFrameCompletedIncl_reads_target K c i hi a) (Local.dy c)

theorem publishedRawCompletedDyDen_mul_injective (a : OriginalPublishedFrameIndex) :
    Function.Injective (fun z : originalCompletedFiveChartRing K c i hi a =>
      publishedRawCompletedDyDen K c i hi a * z) := by
  letI := publishedRawFrameCompletedIncl_open K c i hi a
  have h := stalkMulInjective_pullback_open (publishedRawFrameCompletedIncl K c i hi a)
    (originalPublishedCompletedGlobalDy K c i hi) (originalPublishedCompletedGlobalDy_stalk_regular K c i hi)
  rw [publishedRawCompletedDyDen_global_read] at h
  exact specMulInjective_of_stalkMulInjective
    (CommRingCat.of (originalCompletedFiveChartRing K c i hi a)) (publishedRawCompletedDyDen K c i hi a) h

theorem publishedCompletedRawDyDenseRead_kernel_withoutRegularityInputs (a : OriginalPublishedFrameIndex) :
    RingHom.ker (publishedCompletedRawDyDenseRead K c i hi a) =
      RingHom.ker (rawOriginalCompletedFiveRead K c i hi a) := by
  let q := rawOriginalCompletedFiveRead K c i hi a
  let l := algebraMap (originalCompletedFiveChartRing K c i hi a)
    (Localization.Away (publishedRawCompletedDyDen K c i hi a))
  have hl : Function.Injective l := away_injective_of_mul_injective (publishedRawCompletedDyDen K c i hi a)
    (publishedRawCompletedDyDen_mul_injective K c i hi a)
  ext x
  change l (q x) = 0 ↔ q x = 0
  constructor
  · intro h
    exact hl (h.trans (map_zero l).symm)
  · intro h
    exact (congrArg l h).trans (map_zero l)

#print axioms publishedRawCompletedDyDen_global_read
#print axioms publishedRawCompletedDyDen_mul_injective
#print axioms publishedCompletedRawDyDenseRead_kernel_withoutRegularityInputs
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbient
