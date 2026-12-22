import HROriginalKMPublishedRawOldKernelFromDense
import HROriginalKMCommRingCatSurjPushoutKernel

/-! Exact completion pushout kernel in terms of its actual categorical
slots. The four arrows are the existing geometric pushout. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawFiveGenerators
open W4Universal UniversalResidual RawProjectiveMixedSwitch
open HROriginalRawAmbientFiveFlip HROriginalRawAmbientFiveEquiv
open HROriginalRawAmbientFiveFactor
open HROriginalPublishedRawFrameCompletedSpec HROriginalKMRawAllExactPullbacks
open HROriginalKMPushoutQuotientKernel
open GenericDoubleRoot Weyl Singular
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem rawOriginalCompletedFive_kernel_extension_cat (a : OriginalPublishedFrameIndex) :
    RingHom.ker (rawOriginalCompletedFiveReadCat K c i hi a).hom =
      (RingHom.ker (rawOldChartReadCat K a).hom).map
        (rawCompletedPolynomialChartCatMap K c i hi).hom :=
  pushoutSurjectiveOld_kernel_hom
    (rawOriginalCompletedOverPolynomialChart_isPushout K c i hi a)
    (rawOldChartReadOverPolynomial_surj K a)

#print axioms rawOriginalCompletedFive_kernel_extension_cat
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawFiveGenerators
