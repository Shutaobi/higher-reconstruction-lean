import HROriginalKMPublishedRawCompletedKernelOriginalExtension
import HROriginalKMActualPushoutQuotientLegs

/-! On the true 2×16 original frame rings the two-stage completed
quotient is the literal extension of the original marked graph ideal.
Both the original chart read and the completed ambient polynomial
read are recorded, so this is stronger than an abstract ring iso. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawFiveGenerators
open W4Universal UniversalResidual RawProjectiveMixedSwitch
open HROriginalRawAmbientFiveFlip HROriginalRawAmbientFiveEquiv
open HROriginalPublishedRawFrameCompletedSpec HROriginalKMRawAllExactPullbacks
open HROriginalKMPushoutQuotientKernel
open GenericDoubleRoot Weyl Singular
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)
attribute [local instance] oldKernelAmbientRing oldKernelDenseRing oldKernelCutRing

abbrev publishedRawCompletedExtendedIdeal (a : OriginalPublishedFrameIndex) :
    Ideal (MvPolynomial (Option (Fin 4)) (Local.BaseRing c)) :=
  extendedKernel (rawOldChartReadCat K a) (rawCompletedPolynomialChartCatMap K c i hi)

abbrev PublishedRawCompletedExtendedQuotient (a : OriginalPublishedFrameIndex) :=
  MvPolynomial (Option (Fin 4)) (Local.BaseRing c) ⧸ publishedRawCompletedExtendedIdeal K c i hi a

def publishedRawCompletedExtendedQuotientEquiv (a : OriginalPublishedFrameIndex) :
    PublishedRawCompletedExtendedQuotient K c i hi a ≃+* originalCompletedFiveChartRing K c i hi a :=
  extendedKernelEquiv (rawOldChartReadCat K a) (rawCompletedPolynomialChartCatMap K c i hi)
    (rawOriginalCompletedFiveReadCat K c i hi a) (rawOriginalCompletedFive_kernel_extension_cat K c i hi a)
    (rawOriginalCompletedFiveRead_surj K c i hi a)

def publishedRawCompletedExtendedQuotientFromOld (a : OriginalPublishedFrameIndex) :
    OriginalRawFrameClosureRing K a.1 a.2 →+* PublishedRawCompletedExtendedQuotient K c i hi a :=
  extendOldRingRead (rawOldChartReadCat K a) (rawCompletedPolynomialChartCatMap K c i hi)
    (rawOldChartReadOverPolynomial_surj K a)

theorem publishedRawCompletedExtendedQuotientEquiv_ambient (a : OriginalPublishedFrameIndex)
    (p : MvPolynomial (Option (Fin 4)) (Local.BaseRing c)) :
    publishedRawCompletedExtendedQuotientEquiv K c i hi a
      (Ideal.Quotient.mk (publishedRawCompletedExtendedIdeal K c i hi a) p) =
      rawOriginalCompletedFiveRead K c i hi a p :=
  extendedKernelEquiv_ambient (rawOldChartReadCat K a) (rawCompletedPolynomialChartCatMap K c i hi)
    (rawOriginalCompletedFiveReadCat K c i hi a) (rawOriginalCompletedFive_kernel_extension_cat K c i hi a)
    (rawOriginalCompletedFiveRead_surj K c i hi a) p

theorem publishedRawCompletedExtendedQuotientEquiv_old (a : OriginalPublishedFrameIndex)
    (x : OriginalRawFrameClosureRing K a.1 a.2) :
    publishedRawCompletedExtendedQuotientEquiv K c i hi a
      (publishedRawCompletedExtendedQuotientFromOld K c i hi a x) =
      (rawGraphOldToCompletedCat K c i hi a).hom x :=
  DFunLike.congr_fun
    (extendedKernelEquiv_old (rawOldChartReadCat K a) (rawCompletedPolynomialChartCatMap K c i hi)
      (rawGraphOldToCompletedCat K c i hi a) (rawOriginalCompletedFiveReadCat K c i hi a)
      (rawOriginalCompletedOverPolynomialChart_isPushout K c i hi a)
      (rawOriginalCompletedFive_kernel_extension_cat K c i hi a)
      (rawOriginalCompletedFiveRead_surj K c i hi a) (rawOldChartReadOverPolynomial_surj K a)) x

#print axioms publishedRawCompletedExtendedQuotientEquiv_ambient
#print axioms publishedRawCompletedExtendedQuotientEquiv_old
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawFiveGenerators
