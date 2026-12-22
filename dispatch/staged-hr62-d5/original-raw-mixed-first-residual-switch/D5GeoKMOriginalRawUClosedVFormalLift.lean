import D5GeoKMUniversalOriginalWholeURawPrimeCover
import D5GeoKMUniversalOriginalWholeRawUSixthPu

/-! The literal V-zero closed complement in every original raw u
frame factors through its *actual* P_u alternate ring on all test
rings, not only on residue fields. This uses the already checked
original V,P_u Bézout relation before localizing. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open W4Universal
universe u v
variable (K : Type u) [Field K] [CharZero K]

local instance closedVOriginalRawAmbientRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance closedVOriginalRawChartRing (f : Fin 4 → Bool) : CommRing (OriginalRawFrameClosureRing K false f) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K false f))

variable (f : Fin 4 → Bool) {T : Type v} [CommRing T]

theorem originalRawUClosedV_Pu_unit (φ : OriginalRawFrameClosureRing K false f →+* T)
    (hV : φ (originalWholeRawU_V K f) = 0) :
    IsUnit (φ (originalWholeRawUSixthPuMark K f)) := by
  change IsUnit (φ (originalWholeRawU_Pu K f))
  have hc : IsCoprime (φ (originalWholeRawU_V K f)) (φ (originalWholeRawU_Pu K f)) := by
    apply (Ideal.sup_eq_top_iff_isCoprime (φ (originalWholeRawU_V K f)) (φ (originalWholeRawU_Pu K f))).mp
    rw [← Ideal.span_insert]
    exact originalWholeRawU_V_Pu_unitIdeal K f φ
  obtain ⟨x, y, hxy⟩ := hc
  rw [hV, mul_zero, zero_add] at hxy
  exact isUnit_of_mul_eq_one _ y ((mul_comm _ _).trans hxy)

private def originalRawUClosedVLocLift (φ : OriginalRawFrameClosureRing K false f →+* T)
    (hV : φ (originalWholeRawU_V K f) = 0) :
    Localization.Away (originalWholeRawUSixthPuMark K f) →+* T :=
  IsLocalization.Away.lift (S := Localization.Away (originalWholeRawUSixthPuMark K f))
    (g := φ) (originalWholeRawUSixthPuMark K f) (originalRawUClosedV_Pu_unit K f φ hV)

private theorem originalRawUClosedVLocLift_read (φ : OriginalRawFrameClosureRing K false f →+* T)
    (hV : φ (originalWholeRawU_V K f) = 0) (a : OriginalRawFrameClosureRing K false f) :
    originalRawUClosedVLocLift K f φ hV
      (algebraMap (OriginalRawFrameClosureRing K false f) (Localization.Away (originalWholeRawUSixthPuMark K f)) a) = φ a :=
  IsLocalization.Away.lift_eq _ _ _

def originalRawUClosedVAlternateLift (φ : OriginalRawFrameClosureRing K false f →+* T)
    (hV : φ (originalWholeRawU_V K f) = 0) :
    SixthActualAlternateLocalization K (actualSixthRelativeFrameFlip f) →+* T :=
  (originalRawUClosedVLocLift K f φ hV).comp (originalWholeRawUSixthPuEquiv K f).symm.toRingHom

theorem originalRawUClosedVAlternateLift_read (φ : OriginalRawFrameClosureRing K false f →+* T)
    (hV : φ (originalWholeRawU_V K f) = 0) (a : OriginalRawFrameClosureRing K false f) :
    originalRawUClosedVAlternateLift K f φ hV (originalWholeRawUSixthPuRead K f a) = φ a := by
  let e := originalWholeRawUSixthPuEquiv K f
  let i := algebraMap (OriginalRawFrameClosureRing K false f) (Localization.Away (originalWholeRawUSixthPuMark K f))
  change originalRawUClosedVLocLift K f φ hV (e.symm (e (i a))) = φ a
  rw [RingEquiv.symm_apply_apply]
  exact originalRawUClosedVLocLift_read K f φ hV a

theorem originalRawUClosedVAlternateLift_unique (φ : OriginalRawFrameClosureRing K false f →+* T)
    (hV : φ (originalWholeRawU_V K f) = 0)
    (ψ : SixthActualAlternateLocalization K (actualSixthRelativeFrameFlip f) →+* T)
    (hψ : ψ.comp (originalWholeRawUSixthPuRead K f) = φ) :
    ψ = originalRawUClosedVAlternateLift K f φ hV := by
  let e := originalWholeRawUSixthPuEquiv K f
  have he : ψ.comp e.toRingHom = originalRawUClosedVLocLift K f φ hV := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (originalWholeRawUSixthPuMark K f))
    apply RingHom.ext
    intro a
    change ψ (originalWholeRawUSixthPuRead K f a) = originalRawUClosedVLocLift K f φ hV
      (algebraMap (OriginalRawFrameClosureRing K false f) (Localization.Away (originalWholeRawUSixthPuMark K f)) a)
    exact (DFunLike.congr_fun hψ a).trans (originalRawUClosedVLocLift_read K f φ hV a).symm
  apply RingHom.ext
  intro z
  obtain ⟨a, rfl⟩ := e.surjective z
  change ψ (e a) = originalRawUClosedVLocLift K f φ hV (e.symm (e a))
  rw [RingEquiv.symm_apply_apply]
  exact DFunLike.congr_fun he a

#print axioms originalRawUClosedV_Pu_unit
#print axioms originalRawUClosedVAlternateLift_read
#print axioms originalRawUClosedVAlternateLift_unique

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
