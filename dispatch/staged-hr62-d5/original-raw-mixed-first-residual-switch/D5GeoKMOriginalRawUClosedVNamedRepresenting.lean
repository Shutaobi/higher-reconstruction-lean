import D5GeoKMOriginalRawUClosedVBoundaryOnly

/-! For either surviving original u-frame, the actual closed V=0
condition agrees with the named sixth V=0 condition on every test
ring, with a unique lift, without any flatness or glue hypothesis. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open W4Universal
universe u v
variable (K : Type u) [Field K] [CharZero K]

local instance closedVNamedOriginalAmbientRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance closedVNamedOriginalRawRing (f : Fin 4 → Bool) : CommRing (OriginalRawFrameClosureRing K false f) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K false f))

variable (f : Fin 4 → Bool) (hf : originalRawSixthBoundaryFrame f)

private def originalRawUClosedVNamed_whole :
    SixthActualAlternateLocalization K (actualSixthRelativeFrameFlip f) ≃+* OldUPrincipal K :=
  sixthActualAlternateWholeEquiv K (actualSixthRelativeFrameFlip f) ((originalRawSixthBoundaryFrame_exponent_zero f).mpr hf)

def originalRawUClosedVNamedRead : OriginalRawFrameClosureRing K false f →+* OldUPrincipal K :=
  (originalRawUClosedVNamed_whole K f hf).toRingHom.comp (originalWholeRawUSixthPuRead K f)

theorem originalRawUClosedVNamedRead_V :
    originalRawUClosedVNamedRead K f hf (originalWholeRawU_V K f) = oldUBaseToPu K (oldUV K) := by
  change originalRawUClosedVNamed_whole K f hf
    (originalWholeRawUSixthPuRead K f (originalWholeRawU_V K f)) = _
  rw [originalRawUClosedV_actual_read]
  exact sixthActualAlternateWholeEquiv_base K (actualSixthRelativeFrameFlip f)
    ((originalRawSixthBoundaryFrame_exponent_zero f).mpr hf) (oldUBaseToPu K (oldUV K))

theorem originalRawUClosedVNamed_unique_lift {T : Type v} [CommRing T]
    (φ : OriginalRawFrameClosureRing K false f →+* T) (hV : φ (originalWholeRawU_V K f) = 0) :
    ∃! ψ : OldUPrincipal K →+* T, ψ (oldUBaseToPu K (oldUV K)) = 0 ∧
      ψ.comp (originalRawUClosedVNamedRead K f hf) = φ := by
  let e := originalRawUClosedVNamed_whole K f hf
  let q := originalRawUClosedVAlternateLift K f φ hV
  let ψ := q.comp e.symm.toRingHom
  have hc : ψ.comp (originalRawUClosedVNamedRead K f hf) = φ := by
    apply RingHom.ext
    intro a
    change q (e.symm (e (originalWholeRawUSixthPuRead K f a))) = _
    rw [RingEquiv.symm_apply_apply]
    exact originalRawUClosedVAlternateLift_read K f φ hV a
  have hv : ψ (oldUBaseToPu K (oldUV K)) = 0 := by
    rw [← originalRawUClosedVNamedRead_V K f hf]
    exact (DFunLike.congr_fun hc (originalWholeRawU_V K f)).trans hV
  refine ⟨ψ, ⟨hv, hc⟩, ?_⟩
  intro g hg
  have hgc : (g.comp e.toRingHom).comp (originalWholeRawUSixthPuRead K f) = φ := by
    calc
      _ = g.comp (originalRawUClosedVNamedRead K f hf) := by
        apply RingHom.ext
        intro a
        rfl
      _ = φ := hg.2
  have h : g.comp e.toRingHom = q :=
    originalRawUClosedVAlternateLift_unique K f φ hV (g.comp e.toRingHom) hgc
  apply RingHom.ext
  intro a
  have ha := DFunLike.congr_fun h (e.symm a)
  change g (e (e.symm a)) = q (e.symm a) at ha
  rw [RingEquiv.apply_symm_apply] at ha
  exact ha

#print axioms originalRawUClosedVNamedRead_V
#print axioms originalRawUClosedVNamed_unique_lift

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
