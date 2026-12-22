import HROriginalKMWireBase
import HROriginalKMRawGraphPrincipalOpens
import D5GeoKMUniversalFirstActualULocalizedWireKernel

/-! The genuine whole, same-side residual, and mixed affine graph
rings all lie over the *one* original contraction hypersurface ring
HROriginalWireBase.Surface. Its literal equation vanishes in both
whole raw graph kernel cuts before either first coordinate is inverted. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open W4Universal UniversalResidual RawProjectiveMixedSwitch HROriginalWireBase HROriginalKMRawGraphPrincipalOpens
universe u v w
variable (K : Type u) [Field K]

theorem originalRawSurfaceRead_comp_of {A : Type v} [CommRing A] {B : Type w} [CommRing B]
    (f : FirstUProduct K →+* A) (g : FirstUProduct K →+* B) (e : A →+* B)
    (hf : f (firstUProdF K) = 0) (hg : g (firstUProdF K) = 0) (he : e.comp f = g) :
    e.comp (readSurface K f hf) = readSurface K g hg := by
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  intro a
  change e (readSurface K f hf (Ideal.Quotient.mk (EquationIdeal K) a)) =
    readSurface K g hg (Ideal.Quotient.mk (EquationIdeal K) a)
  rw [readSurface, readSurface, Ideal.Quotient.lift_mk, Ideal.Quotient.lift_mk]
  exact DFunLike.congr_fun he (rawInAmbient K a)

variable [CharZero K]

local instance rawSurfaceOriginalPolynomial : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)

private theorem originalRawFrameAmbientEquation (s : Bool) (f : Fin 4 → Bool) :
    wholeRawSameSideBaseDense K s f (MvPolynomial.C (firstUProdF K)) = 0 := by
  cases s
  · change firstOriginalUFrameCommon_read K f (MvPolynomial.C (firstUProdF K)) = 0
    have h₀ : firstOriginalUFrameCommon_read K f (MvPolynomial.C (firstUProdF K)) = firstOriginalUCommon K (firstUProdF K) :=
      MvPolynomial.eval₂Hom_C _ _ _
    rw [h₀]
    have h : firstURawToChart K (firstUProdF K) = 0 := RingHom.mem_ker.mp (by
      rw [firstURawToChart_ker]
      exact firstUProdF_mem_wire K)
    change exactSixthVToOldVDenseU K (universalSixthChartRead K (firstURawToChart K (firstUProdF K))) = 0
    rw [h, map_zero, map_zero]
  · change firstOriginalVFrameCommon_read K f (MvPolynomial.C (firstUProdF K)) = 0
    have h₀ : firstOriginalVFrameCommon_read K f (MvPolynomial.C (firstUProdF K)) = firstOriginalVCommon K (firstUProdF K) :=
      MvPolynomial.eval₂Hom_C _ _ _
    rw [h₀]
    have h₁ : firstVProductCutRead K (firstUProdF K) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (firstVProdF_mem_wire K)
    have h : firstVRawToOldV K (firstUProdF K) = 0 := by
      rw [← firstVProductCutToChart_read, h₁, map_zero]
    change exactOldVDenseURead K (oldVOpen K (firstVRawToOldV K (firstUProdF K))) = 0
    simp only [h, map_zero]

def originalWholeRawGraphSurfaceCoeff (s : Bool) (f : Fin 4 → Bool) :
    FirstUProduct K →+* originalRawFrameRing K s f :=
  (ActualGraphCut.cutRead (wholeRawSameSideBaseDense K s f)).comp MvPolynomial.C

theorem originalWholeRawGraphSurfaceCoeff_F (s : Bool) (f : Fin 4 → Bool) :
    originalWholeRawGraphSurfaceCoeff K s f (firstUProdF K) = 0 := by
  change Ideal.Quotient.mk (RingHom.ker (wholeRawSameSideBaseDense K s f)) (MvPolynomial.C (firstUProdF K)) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (RingHom.mem_ker.mpr (originalRawFrameAmbientEquation K s f))

def originalWholeRawGraphSurfaceRead (s : Bool) (f : Fin 4 → Bool) : HROriginalWireBase.Surface K →+* originalRawFrameRing K s f :=
  readSurface K (originalWholeRawGraphSurfaceCoeff K s f) (originalWholeRawGraphSurfaceCoeff_F K s f)

def originalSameSideGraphSurfaceCoeff (s : Bool) (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    FirstUProduct K →+* WholeRawSameSideCut K s f J :=
  (ActualGraphCut.cutRead (wholeRawSameSideDense K s f J)).comp
    ((openRead (FirstUProduct K) J).comp MvPolynomial.C)

theorem originalWholeRawGraphSurfaceCoeff_restrict (s : Bool) (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    (rawSameSideFstRing K s f J).comp (originalWholeRawGraphSurfaceCoeff K s f) =
      originalSameSideGraphSurfaceCoeff K s f J :=
  RingHom.ext (fun a => rawSameSideFstRing_mk K s f J (MvPolynomial.C a))

theorem originalSameSideGraphSurfaceCoeff_F (s : Bool) (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    originalSameSideGraphSurfaceCoeff K s f J (firstUProdF K) = 0 := by
  rw [← originalWholeRawGraphSurfaceCoeff_restrict K s f J, RingHom.comp_apply,
    originalWholeRawGraphSurfaceCoeff_F, map_zero]

def originalSameSideGraphSurfaceRead (s : Bool) (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    HROriginalWireBase.Surface K →+* WholeRawSameSideCut K s f J :=
  readSurface K (originalSameSideGraphSurfaceCoeff K s f J) (originalSameSideGraphSurfaceCoeff_F K s f J)

def originalMixedGraphSurfaceCoeff (s : Bool) (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    FirstUProduct K →+* ActualRawProjectiveFrameCut K ⟨s, f⟩ J :=
  (ActualGraphCut.cutRead (actualRawProjectiveFrameDense K ⟨s, f⟩ J)).comp
    ((openRead (FirstRawProjectiveReciprocal K) J).comp (MvPolynomial.C.comp (firstRawProjectiveRead K)))

theorem originalSameSideGraphSurfaceCoeff_restrict (s : Bool) (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    (wholeRawSameSideCutFirstRatioRestriction K s f J).comp (originalSameSideGraphSurfaceCoeff K s f J) =
      originalMixedGraphSurfaceCoeff K s f J := by
  apply RingHom.ext
  intro a
  change wholeRawSameSideCutFirstRatioRestriction K s f J
    (ActualGraphCut.cutRead (wholeRawSameSideDense K s f J) (openRead (FirstUProduct K) J (MvPolynomial.C a))) =
      ActualGraphCut.cutRead (actualRawProjectiveFrameDense K ⟨s, f⟩ J)
        (openRead (FirstRawProjectiveReciprocal K) J (MvPolynomial.C (firstRawProjectiveRead K a)))
  rw [wholeRawSameSideCutFirstRatioRestriction_mk, actualRawResidualToFirstRatio_C]

theorem originalMixedGraphSurfaceCoeff_F (s : Bool) (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    originalMixedGraphSurfaceCoeff K s f J (firstUProdF K) = 0 := by
  rw [← originalSameSideGraphSurfaceCoeff_restrict K s f J, RingHom.comp_apply,
    originalSameSideGraphSurfaceCoeff_F, map_zero]

def originalMixedGraphSurfaceRead (s : Bool) (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    HROriginalWireBase.Surface K →+* ActualRawProjectiveFrameCut K ⟨s, f⟩ J :=
  readSurface K (originalMixedGraphSurfaceCoeff K s f J) (originalMixedGraphSurfaceCoeff_F K s f J)

theorem originalWholeRawGraphSurfaceRead_restrict (s : Bool) (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    (rawSameSideFstRing K s f J).comp (originalWholeRawGraphSurfaceRead K s f) = originalSameSideGraphSurfaceRead K s f J :=
  originalRawSurfaceRead_comp_of K _ _ _ (originalWholeRawGraphSurfaceCoeff_F K s f)
    (originalSameSideGraphSurfaceCoeff_F K s f J) (originalWholeRawGraphSurfaceCoeff_restrict K s f J)

theorem originalSameSideGraphSurfaceRead_restrict (s : Bool) (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    (wholeRawSameSideCutFirstRatioRestriction K s f J).comp (originalSameSideGraphSurfaceRead K s f J) =
      originalMixedGraphSurfaceRead K s f J :=
  originalRawSurfaceRead_comp_of K _ _ _ (originalSameSideGraphSurfaceCoeff_F K s f J)
    (originalMixedGraphSurfaceCoeff_F K s f J) (originalSameSideGraphSurfaceCoeff_restrict K s f J)

#print axioms originalWholeRawGraphSurfaceCoeff_F
#print axioms originalSameSideGraphSurfaceRead_restrict
#print axioms originalWholeRawGraphSurfaceRead_restrict

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
