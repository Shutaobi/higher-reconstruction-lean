import HROriginalKMPublishedCompletedRawFiveCartesian
import HROriginalKMPushoutQuotientKernel

/-! On each actual old 2×16 marked affine frame the graph ideal is
the kernel of the old dense read. The literal two original base changes
extend this ideal to the completed five-coordinate polynomial frame,
by genuine ring pushout, without a flatness assumption. -/
open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawFiveGenerators
open W4Universal UniversalResidual RawProjectiveMixedSwitch
open HROriginalRawAmbientFiveFlip HROriginalRawAmbientFiveEquiv
open HROriginalRawAmbientFiveFactor
open HROriginalPublishedRawFrameCompletedSpec HROriginalKMRawAllExactPullbacks
open HROriginalKMPushoutQuotientKernel
open GenericDoubleRoot Weyl Singular
universe u

private theorem precomposedCutRead_kernel
    {B A D : Type u} [CommRing B] [CommRing A] [CommRing D]
    (p : B →+* A) (g : A →+* D) :
    RingHom.ker ((Ideal.Quotient.mk (RingHom.ker g)).comp p) =
      RingHom.ker (g.comp p) := by
  ext x
  change Ideal.Quotient.mk (RingHom.ker g) (p x) = 0 ↔ g (p x) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.trans RingHom.mem_ker

variable (K : Type u) [Field K] [CharZero K]

local instance oldKernelAmbientRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance oldKernelDenseRing : CommRing (OldVDenseU K) :=
  inferInstanceAs (CommRing (Localization.Away (gCoeff K (MvPolynomial.X none))))
local instance oldKernelCutRing (a : OriginalPublishedFrameIndex) :
    CommRing (OriginalRawFrameClosureRing K a.1 a.2) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K a.1 a.2))

theorem rawOldChartReadOverPolynomial_surj (a : OriginalPublishedFrameIndex) :
    Function.Surjective (rawOldChartReadOverPolynomial K a) := by
  have hq : Function.Surjective (rawOriginalQuotientRead K a) := Ideal.Quotient.mk_surjective
  intro x
  obtain ⟨y, hy⟩ := (hq.comp (originalRawAmbientMarkedFiveEquiv K).surjective) x
  exact ⟨y, (DFunLike.congr_fun (rawOriginalOldFiveRead_polynomial K a) y).trans hy⟩

theorem rawOldChartReadOverPolynomial_kernel_dense (a : OriginalPublishedFrameIndex) :
    RingHom.ker (rawOldChartReadOverPolynomial K a) =
      RingHom.ker ((wholeRawSameSideBaseDense K a.1 a.2).comp
        (originalRawAmbientMarkedFiveEquiv K).toRingHom) := by
  have h : rawOldChartReadOverPolynomial K a =
      (rawOriginalQuotientRead K a).comp (originalRawAmbientMarkedFiveEquiv K).toRingHom :=
    rawOriginalOldFiveRead_polynomial K a
  rw [h]
  exact precomposedCutRead_kernel (originalRawAmbientMarkedFiveEquiv K).toRingHom
    (wholeRawSameSideBaseDense K a.1 a.2)

variable (c i : K) (hi : i ^ 2 = -1)

theorem rawOriginalCompletedFive_kernel_extension (a : OriginalPublishedFrameIndex) :
    RingHom.ker (rawOriginalCompletedFiveRead K c i hi a) =
      (RingHom.ker (rawOldChartReadOverPolynomial K a)).map
        (rawCompletedPolynomialChartMap K c i hi) :=
  pushoutSurjectiveOld_kernel (f := rawOldChartReadOverPolynomial K a)
    (s := rawCompletedPolynomialChartMap K c i hi)
    (a := (rawGraphOldToCompletedCat K c i hi a).hom)
    (b := rawOriginalCompletedFiveRead K c i hi a)
    (rawOriginalCompletedOverPolynomialChart_isPushout K c i hi a)
    (rawOldChartReadOverPolynomial_surj K a)

theorem rawOriginalCompletedFive_kernel_extension_original_dense
    (a : OriginalPublishedFrameIndex) :
    RingHom.ker (rawOriginalCompletedFiveRead K c i hi a) =
      (RingHom.ker ((wholeRawSameSideBaseDense K a.1 a.2).comp
        (originalRawAmbientMarkedFiveEquiv K).toRingHom)).map
        (rawCompletedPolynomialChartMap K c i hi) := by
  rw [rawOriginalCompletedFive_kernel_extension, rawOldChartReadOverPolynomial_kernel_dense]

#print axioms rawOldChartReadOverPolynomial_surj
#print axioms rawOldChartReadOverPolynomial_kernel_dense
#print axioms rawOriginalCompletedFive_kernel_extension
#print axioms rawOriginalCompletedFive_kernel_extension_original_dense
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawFiveGenerators
