import HROriginalKMPublishedRawCompletedKernelCat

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

variable (K : Type u) [Field K] [CharZero K]

local instance oldKernelAmbientRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance oldKernelDenseRing : CommRing (OldVDenseU K) :=
  inferInstanceAs (CommRing (Localization.Away (gCoeff K (MvPolynomial.X none))))
local instance oldKernelCutRing (a : OriginalPublishedFrameIndex) :
    CommRing (OriginalRawFrameClosureRing K a.1 a.2) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K a.1 a.2))

variable (c i : K) (hi : i ^ 2 = -1)

theorem rawOriginalCompletedFive_kernel_extension (a : OriginalPublishedFrameIndex) :
    RingHom.ker (rawOriginalCompletedFiveRead K c i hi a) =
      (RingHom.ker (rawOldChartReadOverPolynomial K a)).map
        (rawCompletedPolynomialChartMap K c i hi) :=
  rawOriginalCompletedFive_kernel_extension_cat K c i hi a

theorem rawOriginalCompletedFive_kernel_extension_original_dense
    (a : OriginalPublishedFrameIndex) :
    RingHom.ker (rawOriginalCompletedFiveRead K c i hi a) =
      (RingHom.ker ((wholeRawSameSideBaseDense K a.1 a.2).comp
        (originalRawAmbientMarkedFiveEquiv K).toRingHom)).map
        (rawCompletedPolynomialChartMap K c i hi) := by
  rw [rawOriginalCompletedFive_kernel_extension, rawOldChartReadOverPolynomial_kernel_dense]

#print axioms rawOriginalCompletedFive_kernel_extension
#print axioms rawOriginalCompletedFive_kernel_extension_original_dense
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawFiveGenerators
