import D5GeoKMUniversalOriginalRawGraphSurfaceRead
import D5GeoKMUniversalOriginalWholeRawUSixthPu
import D5GeoKMUniversalFirstActualULocalizedWireKernel
import HROriginalKMSecondChartOriginalSurfaceRing

/-! The raw u-to-P_u alternate map reads the same original contraction
Surface as the independent old U wire cone followed by localization.
No V inversion is used in either direction of the comparison. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open W4Universal UniversalResidual HROriginalWireBase
universe u
variable (K : Type u) [Field K]

local instance originalAlternateUSurfaceRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)

private def actualOriginalUWireCutToOld : FirstUProductCut K →+* OldUChart K :=
  Ideal.Quotient.lift (firstUProdWireIdeal K) (firstURawToChart K) (fun a ha =>
    RingHom.mem_ker.mp (by rwa [firstURawToChart_ker]))

private theorem actualOriginalUWireCutToOld_read (a : FirstUProduct K) :
    actualOriginalUWireCutToOld K (firstUProductCutRead K a) = firstURawToChart K a :=
  Ideal.Quotient.lift_mk _ _ _

def originalOldUPuSurfaceRead : HROriginalWireBase.Surface K →+* OldUPrincipal K :=
  ((oldUPrincipalRead K).comp (actualOriginalUWireCutToOld K)).comp (HROriginalWireBase.uRead K)

theorem originalOldUPuSurfaceRead_eq_namedSixth :
    originalOldUPuSurfaceRead K = HROriginalSecondChartOriginalSurface.originalSixthSurfaceScalar K := by
  have hu : actualOriginalUWireCutToOld K = (actualFirstUCutEquiv K).toRingHom := by
    apply Ideal.Quotient.ringHom_ext
    apply RingHom.ext
    intro a
    change actualOriginalUWireCutToOld K (firstUProductCutRead K a) =
      firstUProductCutToChart K (firstUProductCutRead K a)
    rw [actualOriginalUWireCutToOld_read, firstUProductCutToChart_read]
  change ((oldUPrincipalRead K).comp (actualOriginalUWireCutToOld K)).comp (HROriginalWireBase.uRead K) =
    (oldUPrincipalRead K).comp ((actualFirstUCutEquiv K).toRingHom.comp (HROriginalWireBase.uRead K))
  simp only [hu, RingHom.comp_assoc]

variable [CharZero K]

def originalSixthAlternateSurfaceRead (flip : Fin 4 → Bool) :
    HROriginalWireBase.Surface K →+* SixthActualAlternateLocalization K flip :=
  (algebraMap (OldUPrincipal K) (SixthActualAlternateLocalization K flip)).comp (originalOldUPuSurfaceRead K)

private def originalSixthAlternateSurfaceCoeff (flip : Fin 4 → Bool) :
    FirstUProduct K →+* SixthActualAlternateLocalization K flip :=
  (algebraMap (OldUPrincipal K) (SixthActualAlternateLocalization K flip)).comp
    ((oldUPrincipalRead K).comp (firstURawToChart K))

private theorem originalSixthAlternateSurfaceCoeff_F (flip : Fin 4 → Bool) :
    originalSixthAlternateSurfaceCoeff K flip (firstUProdF K) = 0 := by
  have h : firstURawToChart K (firstUProdF K) = 0 := RingHom.mem_ker.mp (by
    rw [firstURawToChart_ker]
    exact firstUProdF_mem_wire K)
  change algebraMap (OldUPrincipal K) (SixthActualAlternateLocalization K flip)
    (oldUPrincipalRead K (firstURawToChart K (firstUProdF K))) = 0
  rw [h, map_zero, map_zero]

private theorem originalSixthAlternateSurface_fromRaw (flip : Fin 4 → Bool) :
    originalSixthAlternateSurfaceRead K flip =
      readSurface K (originalSixthAlternateSurfaceCoeff K flip) (originalSixthAlternateSurfaceCoeff_F K flip) := by
  let e := (algebraMap (OldUPrincipal K) (SixthActualAlternateLocalization K flip)).comp
    ((oldUPrincipalRead K).comp (actualOriginalUWireCutToOld K))
  have h : originalSixthAlternateSurfaceRead K flip = e.comp (uRead K) := by
    apply RingHom.ext
    intro a
    rfl
  rw [h]
  change e.comp (readSurface K (firstUProductCutRead K)
    (Ideal.Quotient.eq_zero_iff_mem.mpr (firstUProdF_mem_wire K))) = _
  have he : e.comp (firstUProductCutRead K) = originalSixthAlternateSurfaceCoeff K flip := by
    apply RingHom.ext
    intro a
    change algebraMap (OldUPrincipal K) (SixthActualAlternateLocalization K flip)
        (oldUPrincipalRead K (actualOriginalUWireCutToOld K (firstUProductCutRead K a))) =
      algebraMap (OldUPrincipal K) (SixthActualAlternateLocalization K flip)
        (oldUPrincipalRead K (firstURawToChart K a))
    rw [actualOriginalUWireCutToOld_read]
  exact originalRawSurfaceRead_comp_of K (A := FirstUProductCut K) (B := SixthActualAlternateLocalization K flip)
    (firstUProductCutRead K) (originalSixthAlternateSurfaceCoeff K flip) e
    (Ideal.Quotient.eq_zero_iff_mem.mpr (firstUProdF_mem_wire K))
    (originalSixthAlternateSurfaceCoeff_F K flip) he

private theorem originalWholeRawUSixthPu_surfaceCoeff (f : Fin 4 → Bool) :
    (originalWholeRawUSixthPuRead K f).comp (originalWholeRawGraphSurfaceCoeff K false f) =
      originalSixthAlternateSurfaceCoeff K (actualSixthRelativeFrameFlip f) := by
  apply RingHom.ext
  intro a
  exact originalWholeRawUSixthPuRead_C K f a

theorem originalWholeRawUSixthPuSurface_commutes (f : Fin 4 → Bool) :
    (originalWholeRawUSixthPuRead K f).comp (originalWholeRawGraphSurfaceRead K false f) =
      originalSixthAlternateSurfaceRead K (actualSixthRelativeFrameFlip f) := by
  rw [originalSixthAlternateSurface_fromRaw]
  exact originalRawSurfaceRead_comp_of K (originalWholeRawGraphSurfaceCoeff K false f)
    (originalSixthAlternateSurfaceCoeff K (actualSixthRelativeFrameFlip f)) (originalWholeRawUSixthPuRead K f)
    (originalWholeRawGraphSurfaceCoeff_F K false f) (originalSixthAlternateSurfaceCoeff_F K (actualSixthRelativeFrameFlip f))
    (originalWholeRawUSixthPu_surfaceCoeff K f)

#print axioms originalOldUPuSurfaceRead
#print axioms originalOldUPuSurfaceRead_eq_namedSixth
#print axioms originalSixthAlternateSurfaceRead
#print axioms originalWholeRawUSixthPuSurface_commutes

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
