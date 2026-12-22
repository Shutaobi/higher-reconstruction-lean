import D5ActualOriginalOldDenseDomain
import HROriginalKMIndependentOldRawIso

/-! On every original raw frame, the dense map is the literal kernel
quotient read into the same OldVDenseU. It makes that chart a domain
and the precise local Scheme map has dense range. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMIndependentOldRawAtlas
open W4Universal HROriginalKMRawAllExactPullbacks HROriginalKMRawWholeDenseAgreement
open HROriginalKMOriginalRawClosureCandidate
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance actualOldRawBeforeCommRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance actualOldRawDenseCommRing : CommRing (OldVDenseU K) :=
  inferInstanceAs (CommRing (Localization.Away (gCoeff K (MvPolynomial.X none))))
local instance actualOldRawFrameCommRing (s : Bool) (f : Fin 4 → Bool) :
    CommRing (OriginalRawFrameClosureRing K s f) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K s f))

theorem originalOldRawFrameRing_isDomain (a : OriginalPublishedFrameIndex) :
    IsDomain (OriginalRawFrameClosureRing K a.1 a.2) := by
  letI : IsDomain (OldVDenseU K) := originalOldDenseU_isDomain K
  exact Function.Injective.isDomain ((wholeRawSameSideBaseDense K a.1 a.2).kerLift)
    (RingHom.kerLift_injective (wholeRawSameSideBaseDense K a.1 a.2))

theorem originalOldRawFrameDense_dense (a : OriginalPublishedFrameIndex) :
    DenseRange (originalRawFrameDenseToClosure K a.1 a.2).base := by
  let f : OriginalRawFrameClosureRing K a.1 a.2 →+* OldVDenseU K :=
    (wholeRawSameSideBaseDense K a.1 a.2).kerLift
  change DenseRange (PrimeSpectrum.comap f)
  apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical f).mpr
  have h : RingHom.ker f = ⊥ :=
    (RingHom.injective_iff_ker_eq_bot f).mp (RingHom.kerLift_injective (wholeRawSameSideBaseDense K a.1 a.2))
  rw [h]
  exact bot_le

#print axioms originalOldRawFrameRing_isDomain
#print axioms originalOldRawFrameDense_dense
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMIndependentOldRawAtlas
end
