import D5GeoKMUniversalOriginalRawWholeFramesFirstRatioTransition
import D5GeoKMUniversalOriginalRawFrameActualDenseSpecOpen
import D5GeoKMUniversalOriginalRawGraphSurfaceRead

/-! At the actual *whole* original reciprocal first opening, no
residual variable is inverted. The bare first swap fixes the marked
lower Surface coordinates, and hence the original dense maps read the
same Surface from the unswitched raw u and v frames. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open HROriginalWireBase
universe u
variable (K : Type u) [Field K]

local instance bareFirstSurfaceAmbient : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance bareFirstSurfaceLocalizedAmbient : CommRing (OriginalRawWholeFirstRatioOpen K) :=
  inferInstanceAs (CommRing (Localization.Away (originalRawWholeFirstRatio K)))

theorem originalBareFirstRatioFlip_fixed_coefficient (a : FirstUProduct K)
    (ha : firstRawProjectiveFlip K (firstRawProjectiveRead K a) = firstRawProjectiveRead K a) :
    originalRawWholeFirstRatioFlip K (originalRawWholeFirstRatioRead K (MvPolynomial.C a)) =
      originalRawWholeFirstRatioRead K (MvPolynomial.C a) := by
  apply (originalRawWholeFirstRatioPresentation K).injective
  rw [originalRawWholeFirstRatioFlip_presentation, originalRawWholeFirstRatioPresentation_read,
    originalRawWholeFirstRatioPresentation_read, MvPolynomial.map_C]
  change firstRawReciprocalFourFlip K (MvPolynomial.C (firstRawProjectiveRead K a)) =
    MvPolynomial.C (firstRawProjectiveRead K a)
  rw [firstRawReciprocalFourFlip_C, ha]

variable [CharZero K]

private theorem originalBareFirstRatio_dense_fixed (f : Fin 4 → Bool) (a : FirstUProduct K)
    (ha : firstRawProjectiveFlip K (firstRawProjectiveRead K a) = firstRawProjectiveRead K a) :
    wholeRawSameSideBaseDense K false f (MvPolynomial.C a) =
      wholeRawSameSideBaseDense K true f (MvPolynomial.C a) := by
  let x : FirstOriginalReciprocalRawFour K := MvPolynomial.C a
  let y : OriginalRawWholeFirstRatioOpen K := originalRawWholeFirstRatioRead K x
  have h := DFunLike.congr_fun (originalRawWholeFirstRatioFlip_same_read K f) y
  change originalRawVWholeFirstRatioDense K f (originalRawWholeFirstRatioFlip K
      (originalRawWholeFirstRatioRead K (MvPolynomial.C a))) =
    originalRawUWholeFirstRatioDense K f y at h
  rw [originalBareFirstRatioFlip_fixed_coefficient K a ha] at h
  have hU := DFunLike.congr_fun (originalRawUWholeFirstRatioDense_factor K f) x
  have hV := DFunLike.congr_fun (originalRawVWholeFirstRatioDense_factor K f) x
  exact hU.symm.trans (h.symm.trans hV)

private theorem originalBareFirstRatio_scalar_native (s : Bool) (f : Fin 4 → Bool) (a : FirstUProduct K) :
    originalRawDenseNativeRingRead K s f (originalWholeRawGraphSurfaceCoeff K s f a) =
      wholeRawSameSideBaseDense K s f (MvPolynomial.C a) := by
  change (wholeRawSameSideBaseDense K s f).kerLift
    (Ideal.Quotient.mk (RingHom.ker (wholeRawSameSideBaseDense K s f)) (MvPolynomial.C a)) = _
  rw [RingHom.kerLift_mk]

private theorem originalBareFirstRatio_surfaceCoeff_fixed (f : Fin 4 → Bool) (a : FirstUProduct K)
    (ha : firstRawProjectiveFlip K (firstRawProjectiveRead K a) = firstRawProjectiveRead K a) :
    ((originalRawDenseNativeRingRead K false f).comp (originalWholeRawGraphSurfaceCoeff K false f)) a =
      ((originalRawDenseNativeRingRead K true f).comp (originalWholeRawGraphSurfaceCoeff K true f)) a :=
  (originalBareFirstRatio_scalar_native K false f a).trans
    ((originalBareFirstRatio_dense_fixed K f a ha).trans (originalBareFirstRatio_scalar_native K true f a).symm)

theorem originalWholeRawDenseSurfaceAgree (f : Fin 4 → Bool) :
    (originalRawDenseNativeRingRead K false f).comp (originalWholeRawGraphSurfaceRead K false f) =
      (originalRawDenseNativeRingRead K true f).comp (originalWholeRawGraphSurfaceRead K true f) := by
  let U := originalWholeRawGraphSurfaceCoeff K false f
  let V := originalWholeRawGraphSurfaceCoeff K true f
  let eU := originalRawDenseNativeRingRead K false f
  let eV := originalRawDenseNativeRingRead K true f
  have hu : U (firstUProdF K) = 0 := originalWholeRawGraphSurfaceCoeff_F K false f
  have hv : V (firstUProdF K) = 0 := originalWholeRawGraphSurfaceCoeff_F K true f
  have hU : eU.comp U (firstUProdF K) = 0 := by rw [RingHom.comp_apply, hu, map_zero]
  have hV : eV.comp V (firstUProdF K) = 0 := by rw [RingHom.comp_apply, hv, map_zero]
  change eU.comp (readSurface K U hu) = eV.comp (readSurface K V hv)
  calc
    _ = readSurface K (eU.comp U) hU := originalRawSurfaceRead_comp_of K U (eU.comp U) eU hu hU rfl
    _ = readSurface K (eV.comp V) hV := readSurface_eq_of_original_coordinates K (eU.comp U) (eV.comp V) hU hV
      (fun a => originalBareFirstRatio_surfaceCoeff_fixed K f _ (firstRawProjectiveFlip_scalar K a))
      (originalBareFirstRatio_surfaceCoeff_fixed K f _ (firstRawProjectiveFlip_XY K false))
      (originalBareFirstRatio_surfaceCoeff_fixed K f _ (firstRawProjectiveFlip_XY K true))
      (originalBareFirstRatio_surfaceCoeff_fixed K f _ (firstRawProjectiveFlip_Z K))
      (fun j => originalBareFirstRatio_surfaceCoeff_fixed K f _ (firstRawProjectiveFlip_root K j))
    _ = _ := (originalRawSurfaceRead_comp_of K V (eV.comp V) eV hv hV rfl).symm

#print axioms originalBareFirstRatioFlip_fixed_coefficient
#print axioms originalWholeRawDenseSurfaceAgree

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
