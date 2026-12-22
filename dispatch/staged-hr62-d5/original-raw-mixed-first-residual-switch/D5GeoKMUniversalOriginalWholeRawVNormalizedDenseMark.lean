import D5GeoKMUniversalOriginalWholeRawVNormalizedCommon
import HROriginalKMAwayPresentation

/-! The two original v dense-open descriptions have the literal marked
product as localizer, not just isomorphic targets. The resulting
localization transport induces the exact same dense equivalence. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open W4Universal UniversalResidual
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance originalWholeRawVMarkedAmbient : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance originalWholeRawVMarkedFrame (f : Fin 4 → Bool) :
    CommRing (OriginalRawFrameClosureRing K true f) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K true f))

private theorem originalRawV_normalized_denseScalar :
    firstVRawToOldV K (wholeOriginalVRawDenseScalar K) =
      oldVProduct K * oldVCoeff K (MvPolynomial.X none) := by
  rw [wholeOriginalVRawDenseScalar, firstVRawToOldV_C, map_mul, firstVBase_read_product, firstVBase_read_U]
  rfl

theorem originalWholeRawVNormalizedEquiv_denseDen (f : Fin 4 → Bool) :
    originalWholeRawVNormalizedEquiv K f (originalRawDenseNativeDen K true f) =
      ActualOriginalVFrameCommon.denominator K f := by
  change originalWholeRawVNormalizedEquiv K f
    (ActualGraphCut.cutRead (firstOriginalVFrameCommon_read K f) (MvPolynomial.C (wholeOriginalVRawDenseScalar K))) = _
  rw [originalWholeRawVNormalizedEquiv_mk, firstVWholeRawFrameNormalizedMap, MvPolynomial.map_C,
    originalRawV_normalized_denseScalar]
  change ActualOriginalVFrameCommon.cutCoeff K f (oldVProduct K * oldVCoeff K (MvPolynomial.X none)) =
    ActualOriginalVFrameCommon.cutCoeff K f (oldVProduct K) *
      ActualOriginalVFrameCommon.cutCoeff K f (oldVCoeff K (MvPolynomial.X none))
  exact map_mul (ActualOriginalVFrameCommon.cutCoeff K f) _ _

def originalWholeRawVNormalizedDenseEquiv (f : Fin 4 → Bool) :
    Localization.Away (originalRawDenseNativeDen K true f) ≃+* ActualOriginalVFrameCommon.Product K f :=
  HROriginalKMAwayPresentation.transportAway (originalWholeRawVNormalizedEquiv K f)
    (originalRawDenseNativeDen K true f) (ActualOriginalVFrameCommon.denominator K f)
    (originalWholeRawVNormalizedEquiv_denseDen K f)

theorem originalWholeRawVNormalizedDenseEquiv_read (f : Fin 4 → Bool) (a : OriginalRawFrameClosureRing K true f) :
    originalWholeRawVNormalizedDenseEquiv K f
      (algebraMap (OriginalRawFrameClosureRing K true f) (Localization.Away (originalRawDenseNativeDen K true f)) a) =
    ActualOriginalVFrameCommon.productRead K f (originalWholeRawVNormalizedEquiv K f a) :=
  HROriginalKMAwayPresentation.transportAway_read (originalWholeRawVNormalizedEquiv K f)
    (originalRawDenseNativeDen K true f) (ActualOriginalVFrameCommon.denominator K f)
    (originalWholeRawVNormalizedEquiv_denseDen K f) a

theorem originalWholeRawVNormalizedDenseEquiv_compatible (f : Fin 4 → Bool) :
    (ActualOriginalVFrameCommon.equiv K f).toRingHom.comp (originalWholeRawVNormalizedDenseEquiv K f).toRingHom =
      (originalRawDenseNativeEquiv K true f).toRingHom := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (originalRawDenseNativeDen K true f))
  apply RingHom.ext
  intro a
  let l := algebraMap (OriginalRawFrameClosureRing K true f) (Localization.Away (originalRawDenseNativeDen K true f))
  change ActualOriginalVFrameCommon.equiv K f (originalWholeRawVNormalizedDenseEquiv K f (l a)) =
    originalRawDenseNativeEquiv K true f (l a)
  rw [originalWholeRawVNormalizedDenseEquiv_read]
  have h := DFunLike.congr_fun (originalWholeRawVNormalizedCommon_commutes K f) a
  have g := DFunLike.congr_fun (originalRawDenseNativeEquiv_reads K true f) a
  exact h.trans g.symm

#print axioms originalWholeRawVNormalizedEquiv_denseDen
#print axioms originalWholeRawVNormalizedDenseEquiv_read
#print axioms originalWholeRawVNormalizedDenseEquiv_compatible

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
