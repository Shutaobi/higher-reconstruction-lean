import D5GeoKMUniversalOriginalWholeVPvUDensity
import D5GeoKMUniversalFirstActualVWholeBClosure
import D5GeoKMUniversalOriginalVFrameCutCover

/-! In the literal *whole* raw first-v plus four residual affine ambient,
the original D(P_v U) dense evaluation determines the same graph cut as
the normalized whole original v frame. The extra U is used only in the
fixed evaluation target: the isomorphic original frame-cut ring itself
has no such inversion. This is before specialization or completion. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open W4Universal UniversalResidual
universe u

private theorem rawVFrame_kernel_transport {A B C T : Type u}
    [CommRing A] [CommRing B] [CommRing C] [CommRing T]
    (m : A →+* B) (f : B →+* C) (i : C →+* T) (hi : Function.Injective i) :
    RingHom.ker (i.comp (f.comp m)) = RingHom.ker ((Ideal.Quotient.mk (RingHom.ker f)).comp m) := by
  rw [RingHom.ker_comp_of_injective _ hi, ← RingHom.comap_ker f m,
    ← RingHom.comap_ker (Ideal.Quotient.mk (RingHom.ker f)) m, Ideal.mk_ker]

private def rawVFrame_kernelCutEquiv {A B C T : Type u}
    [CommRing A] [CommRing B] [CommRing C] [CommRing T]
    (m : A →+* B) (f : B →+* C) (i : C →+* T)
    (hm : Function.Surjective m) (hi : Function.Injective i) :
    A ⧸ RingHom.ker (i.comp (f.comp m)) ≃+* B ⧸ RingHom.ker f :=
  (Ideal.quotEquivOfEq (rawVFrame_kernel_transport m f i hi)).trans
    (((Ideal.Quotient.mk (RingHom.ker f)).comp m).quotientKerEquivOfSurjective
      ((Ideal.Quotient.mk_surjective (I := RingHom.ker f)).comp hm))

private theorem rawVFrame_kernelCutEquiv_mk {A B C T : Type u}
    [CommRing A] [CommRing B] [CommRing C] [CommRing T]
    (m : A →+* B) (f : B →+* C) (i : C →+* T)
    (hm : Function.Surjective m) (hi : Function.Injective i) (a : A) :
    rawVFrame_kernelCutEquiv m f i hm hi (Ideal.Quotient.mk (RingHom.ker (i.comp (f.comp m))) a) =
      Ideal.Quotient.mk (RingHom.ker f) (m a) := by
  rw [rawVFrame_kernelCutEquiv, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk, RingHom.comp_apply]

variable (K : Type u) [Field K] [CharZero K]

abbrev FirstVWholeRawFrameAmbient := MvPolynomial (Fin 4) (FirstUProduct K)

local instance firstVWholeRawFrameAmbientRing : CommRing (FirstVWholeRawFrameAmbient K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)

def firstVWholeRawFrameNormalizedMap : FirstVWholeRawFrameAmbient K →+* ResidualAmbient K :=
  MvPolynomial.map (firstVRawToOldV K)

omit [CharZero K] in
private theorem firstVWholeRawFrameNormalizedMap_surjective :
    Function.Surjective (firstVWholeRawFrameNormalizedMap K) :=
  MvPolynomial.map_surjective (firstVRawToOldV K) (firstVRawToChart_surjective K)

def firstVWholeRawFramePvURead (frame : Fin 4 → Bool) : FirstVWholeRawFrameAmbient K →+* OldVDenseU K :=
  (exactOldVDenseURead K).comp ((actualOriginalVFrameRead K frame).comp (firstVWholeRawFrameNormalizedMap K))

abbrev FirstVWholeRawFrameCut (frame : Fin 4 → Bool) :=
  FirstVWholeRawFrameAmbient K ⧸ RingHom.ker (firstVWholeRawFramePvURead K frame)

theorem firstVWholeRawFramePvURead_kernel (frame : Fin 4 → Bool) :
    RingHom.ker (firstVWholeRawFramePvURead K frame) =
      Ideal.comap (firstVWholeRawFrameNormalizedMap K) (RingHom.ker (actualOriginalVFrameRead K frame)) := by
  rw [firstVWholeRawFramePvURead, RingHom.ker_comp_of_injective _ (originalOldVDenseURead_injective K),
    RingHom.comap_ker]

def firstVWholeRawFrameCutEquiv (frame : Fin 4 → Bool) :
    FirstVWholeRawFrameCut K frame ≃+* ActualOriginalVFrameCut K frame :=
  rawVFrame_kernelCutEquiv (firstVWholeRawFrameNormalizedMap K) (actualOriginalVFrameRead K frame)
    (exactOldVDenseURead K) (firstVWholeRawFrameNormalizedMap_surjective K) (originalOldVDenseURead_injective K)

theorem firstVWholeRawFrameCutEquiv_ambient (frame : Fin 4 → Bool) (a : FirstVWholeRawFrameAmbient K) :
    firstVWholeRawFrameCutEquiv K frame (Ideal.Quotient.mk (RingHom.ker (firstVWholeRawFramePvURead K frame)) a) =
      Ideal.Quotient.mk (RingHom.ker (actualOriginalVFrameRead K frame)) (firstVWholeRawFrameNormalizedMap K a) :=
  rawVFrame_kernelCutEquiv_mk (firstVWholeRawFrameNormalizedMap K) (actualOriginalVFrameRead K frame)
    (exactOldVDenseURead K) (firstVWholeRawFrameNormalizedMap_surjective K) (originalOldVDenseURead_injective K) a

theorem firstVWholeRawFrameCutEquiv_C (frame : Fin 4 → Bool) (a : FirstUProduct K) :
    firstVWholeRawFrameCutEquiv K frame
      (Ideal.Quotient.mk (RingHom.ker (firstVWholeRawFramePvURead K frame)) (MvPolynomial.C a)) =
      Ideal.Quotient.mk (RingHom.ker (actualOriginalVFrameRead K frame)) (MvPolynomial.C (firstVRawToOldV K a)) := by
  rw [firstVWholeRawFrameCutEquiv_ambient, firstVWholeRawFrameNormalizedMap, MvPolynomial.map_C]

theorem firstVWholeRawFrameCutEquiv_X (frame : Fin 4 → Bool) (j : Fin 4) :
    firstVWholeRawFrameCutEquiv K frame
      (Ideal.Quotient.mk (RingHom.ker (firstVWholeRawFramePvURead K frame)) (MvPolynomial.X j)) =
      Ideal.Quotient.mk (RingHom.ker (actualOriginalVFrameRead K frame)) (MvPolynomial.X j) := by
  rw [firstVWholeRawFrameCutEquiv_ambient, firstVWholeRawFrameNormalizedMap, MvPolynomial.map_X]

#print axioms firstVWholeRawFramePvURead_kernel
#print axioms firstVWholeRawFrameCutEquiv
#print axioms firstVWholeRawFrameCutEquiv_ambient
#print axioms firstVWholeRawFrameCutEquiv_C
#print axioms firstVWholeRawFrameCutEquiv_X

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
