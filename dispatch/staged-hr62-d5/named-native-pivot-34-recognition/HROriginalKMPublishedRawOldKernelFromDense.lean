import HROriginalKMPublishedCompletedRawFiveCartesian

/-! On each actual old 2×16 marked affine frame the graph ideal is
the kernel of the old dense read. The pointwise check avoids comparing entire
ring homomorphisms across different presentations of the quotient. -/
open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawFiveGenerators
open W4Universal UniversalResidual RawProjectiveMixedSwitch
open HROriginalRawAmbientFiveFlip HROriginalRawAmbientFiveEquiv
open HROriginalRawAmbientFiveFactor
open HROriginalPublishedRawFrameCompletedSpec HROriginalKMRawAllExactPullbacks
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
  ext z
  let x : FirstOriginalReciprocalRawFour K := originalRawAmbientMarkedFiveEquiv K z
  have hx : rawOldChartReadOverPolynomial K a z = rawOriginalQuotientRead K a x :=
    DFunLike.congr_fun (rawOriginalOldFiveRead_polynomial K a) z
  change rawOldChartReadOverPolynomial K a z = 0 ↔ wholeRawSameSideBaseDense K a.1 a.2 x = 0
  rw [hx]
  change Ideal.Quotient.mk (RingHom.ker (wholeRawSameSideBaseDense K a.1 a.2)) x = 0 ↔ _
  exact Ideal.Quotient.eq_zero_iff_mem.trans RingHom.mem_ker

#print axioms rawOldChartReadOverPolynomial_surj
#print axioms rawOldChartReadOverPolynomial_kernel_dense
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawFiveGenerators
