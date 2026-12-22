import D5GeoKMUniversalOriginalRawReciprocalCommonReads
import D5GeoKMUniversalRawFirstProjectiveMarkedFourReciprocal
import D5GeoKMLocalizedActualGraphCut

/-! Compare the actual graph ideals in the same raw two-stage projective
ambient intersection. The first reciprocal map is the one on the original
literal first projective ambient, fixing all four residual ambient slots.
On this ambient it transports the actual dense read, hence the whole
schematic kernel, and it induces the marked affine-cut equivalence. No
new kernel after Cartan specialization or completion is asserted. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open W4Universal UniversalResidual
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance originalRawReciprocalFourAmbientRing : CommRing (FirstRawReciprocalFourAmbient K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstRawProjectiveReciprocal K)

def originalRawReciprocalUFrameDense (frame : Fin 4 → Bool) :
    FirstRawReciprocalFourAmbient K →+* OldVDenseU K :=
  MvPolynomial.eval₂Hom (originalRawUFirstReciprocalRead K)
    (fun j => exactSixthVToOldVDenseU K (sixthActualAlternateDenseVar K (actualSixthRelativeFrameFlip frame) j))

def originalRawReciprocalVFrameDense (frame : Fin 4 → Bool) :
    FirstRawReciprocalFourAmbient K →+* OldVDenseU K :=
  MvPolynomial.eval₂Hom (originalRawVFirstReciprocalRead K)
    (fun j => exactOldVDenseURead K (actualOriginalVFrameVar K frame j))

theorem originalRawReciprocalUFrameDense_original (frame : Fin 4 → Bool) :
    (originalRawReciprocalUFrameDense K frame).comp (MvPolynomial.map (firstRawProjectiveRead K)) =
      firstOriginalUFrameCommon_read K frame := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change originalRawReciprocalUFrameDense K frame (MvPolynomial.map (firstRawProjectiveRead K) (MvPolynomial.C a)) =
      firstOriginalUFrameCommon_read K frame (MvPolynomial.C a)
    rw [MvPolynomial.map_C]
    have h₁ : originalRawReciprocalUFrameDense K frame (MvPolynomial.C (firstRawProjectiveRead K a)) =
        originalRawUFirstReciprocalRead K (firstRawProjectiveRead K a) := MvPolynomial.eval₂Hom_C _ _ _
    rw [h₁, originalRawUFirstReciprocalRead_base]
    exact (MvPolynomial.eval₂Hom_C _ _ _).symm
  · intro j
    change originalRawReciprocalUFrameDense K frame (MvPolynomial.map (firstRawProjectiveRead K) (MvPolynomial.X j)) =
      firstOriginalUFrameCommon_read K frame (MvPolynomial.X j)
    rw [MvPolynomial.map_X]
    have hu : originalRawReciprocalUFrameDense K frame (MvPolynomial.X j) =
        exactSixthVToOldVDenseU K (sixthActualAlternateDenseVar K (actualSixthRelativeFrameFlip frame) j) :=
      MvPolynomial.eval₂Hom_X' _ _ _
    have hf : firstOriginalUFrameCommon_read K frame (MvPolynomial.X j) =
        exactSixthVToOldVDenseU K (sixthActualAlternateDenseVar K (actualSixthRelativeFrameFlip frame) j) :=
      MvPolynomial.eval₂Hom_X' _ _ _
    exact hu.trans hf.symm

omit [CharZero K] in
theorem originalRawReciprocalVFrameDense_original (frame : Fin 4 → Bool) :
    (originalRawReciprocalVFrameDense K frame).comp (MvPolynomial.map (firstRawProjectiveRead K)) =
      firstOriginalVFrameCommon_read K frame := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change originalRawReciprocalVFrameDense K frame (MvPolynomial.map (firstRawProjectiveRead K) (MvPolynomial.C a)) =
      firstOriginalVFrameCommon_read K frame (MvPolynomial.C a)
    rw [MvPolynomial.map_C]
    have h₁ : originalRawReciprocalVFrameDense K frame (MvPolynomial.C (firstRawProjectiveRead K a)) =
        originalRawVFirstReciprocalRead K (firstRawProjectiveRead K a) := MvPolynomial.eval₂Hom_C _ _ _
    rw [h₁, originalRawVFirstReciprocalRead_base]
    exact (MvPolynomial.eval₂Hom_C _ _ _).symm
  · intro j
    change originalRawReciprocalVFrameDense K frame (MvPolynomial.map (firstRawProjectiveRead K) (MvPolynomial.X j)) =
      firstOriginalVFrameCommon_read K frame (MvPolynomial.X j)
    rw [MvPolynomial.map_X]
    have hv : originalRawReciprocalVFrameDense K frame (MvPolynomial.X j) =
        exactOldVDenseURead K (actualOriginalVFrameVar K frame j) := MvPolynomial.eval₂Hom_X' _ _ _
    have hf : firstOriginalVFrameCommon_read K frame (MvPolynomial.X j) =
        exactOldVDenseURead K (actualOriginalVFrameVar K frame j) := MvPolynomial.eval₂Hom_X' _ _ _
    exact hv.trans hf.symm

theorem originalRawReciprocalFourFrame_same_read (frame : Fin 4 → Bool) :
    (originalRawReciprocalVFrameDense K frame).comp (firstRawReciprocalFourEquiv K).toRingHom =
      originalRawReciprocalUFrameDense K frame := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change originalRawReciprocalVFrameDense K frame (firstRawReciprocalFourFlip K (MvPolynomial.C a)) =
      originalRawReciprocalUFrameDense K frame (MvPolynomial.C a)
    rw [firstRawReciprocalFourFlip_C]
    have hv : originalRawReciprocalVFrameDense K frame (MvPolynomial.C (firstRawProjectiveFlip K a)) =
        originalRawVFirstReciprocalRead K (firstRawProjectiveFlip K a) := MvPolynomial.eval₂Hom_C _ _ _
    have hu : originalRawReciprocalUFrameDense K frame (MvPolynomial.C a) =
        originalRawUFirstReciprocalRead K a := MvPolynomial.eval₂Hom_C _ _ _
    rw [hv, hu]
    exact DFunLike.congr_fun (originalRawFirstReciprocal_same_read K) a
  · intro j
    change originalRawReciprocalVFrameDense K frame (firstRawReciprocalFourFlip K (MvPolynomial.X j)) =
      originalRawReciprocalUFrameDense K frame (MvPolynomial.X j)
    rw [firstRawReciprocalFourFlip_X]
    have hv : originalRawReciprocalVFrameDense K frame (MvPolynomial.X j) =
        exactOldVDenseURead K (actualOriginalVFrameVar K frame j) := MvPolynomial.eval₂Hom_X' _ _ _
    have hu : originalRawReciprocalUFrameDense K frame (MvPolynomial.X j) =
        exactSixthVToOldVDenseU K (sixthActualAlternateDenseVar K (actualSixthRelativeFrameFlip frame) j) :=
      MvPolynomial.eval₂Hom_X' _ _ _
    rw [hv, hu, firstOriginalCommon_residual_frame]

theorem originalRawReciprocalFourFrame_same_kernel (frame : Fin 4 → Bool) :
    Ideal.comap (firstRawReciprocalFourEquiv K).toRingHom (RingHom.ker (originalRawReciprocalVFrameDense K frame)) =
      RingHom.ker (originalRawReciprocalUFrameDense K frame) := by
  rw [RingHom.comap_ker, originalRawReciprocalFourFrame_same_read]

def originalRawReciprocalFourFrame_cutEquiv (frame : Fin 4 → Bool) :
    (FirstRawReciprocalFourAmbient K ⧸ RingHom.ker (originalRawReciprocalUFrameDense K frame)) ≃+*
    (FirstRawReciprocalFourAmbient K ⧸ RingHom.ker (originalRawReciprocalVFrameDense K frame)) :=
  ActualGraphCut.transportAffineCut (originalRawReciprocalUFrameDense K frame)
    (originalRawReciprocalVFrameDense K frame) (firstRawReciprocalFourEquiv K)
    (originalRawReciprocalFourFrame_same_read K frame)

theorem originalRawReciprocalFourFrame_cutEquiv_read (frame : Fin 4 → Bool)
    (a : FirstRawReciprocalFourAmbient K) :
    originalRawReciprocalFourFrame_cutEquiv K frame
      (Ideal.Quotient.mk (RingHom.ker (originalRawReciprocalUFrameDense K frame)) a) =
        Ideal.Quotient.mk (RingHom.ker (originalRawReciprocalVFrameDense K frame))
          (firstRawReciprocalFourEquiv K a) :=
  ActualGraphCut.transportAffineCut_mk (originalRawReciprocalUFrameDense K frame)
    (originalRawReciprocalVFrameDense K frame) (firstRawReciprocalFourEquiv K)
    (originalRawReciprocalFourFrame_same_read K frame) a

#print axioms originalRawReciprocalUFrameDense_original
#print axioms originalRawReciprocalVFrameDense_original
#print axioms originalRawReciprocalFourFrame_same_read
#print axioms originalRawReciprocalFourFrame_same_kernel
#print axioms originalRawReciprocalFourFrame_cutEquiv_read

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
