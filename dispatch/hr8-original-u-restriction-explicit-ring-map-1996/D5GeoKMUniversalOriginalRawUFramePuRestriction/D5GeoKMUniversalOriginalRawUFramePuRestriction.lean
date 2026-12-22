import D5GeoKMRawAmbientPolynomialCoefficientAway
import D5GeoKMUniversalOriginalRawUFrameOnPuCut
import D5GeoKMLocalizedActualGraphCut

/-! Recover the P_u-open of the actual original whole raw u frame cut:
first take the kernel of its fixed old dense arrow in the literal whole
raw ambient, then localize that same cut at the original coefficient.
The result is the actual sixth alternate chart, with its marked original
coordinate map intact. This square is an ordinary localization of the
original kernel; it does not assume invariance under a later base change. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

universe u

private theorem rawCoeffEquiv_kernel_map {A B T : Type u} [CommRing A] [CommRing B] [CommRing T]
    (e : A ≃+* B) (g : B →+* T) :
    RingHom.ker g = Ideal.map e.toRingHom (RingHom.ker (g.comp e.toRingHom)) := by
  rw [← RingHom.comap_ker g e.toRingHom]
  exact (Ideal.map_comap_of_surjective e.toRingHom e.surjective (RingHom.ker g)).symm

private def rawCoeffEquiv_quotient {A B T : Type u} [CommRing A] [CommRing B] [CommRing T]
    (e : A ≃+* B) (g : B →+* T) :
    A ⧸ RingHom.ker (g.comp e.toRingHom) ≃+* B ⧸ RingHom.ker g :=
  Ideal.quotientEquiv (RingHom.ker (g.comp e.toRingHom)) (RingHom.ker g) e (rawCoeffEquiv_kernel_map e g)

private theorem rawCoeffEquiv_quotient_mk {A B T : Type u} [CommRing A] [CommRing B] [CommRing T]
    (e : A ≃+* B) (g : B →+* T) (a : A) :
    rawCoeffEquiv_quotient e g (Ideal.Quotient.mk (RingHom.ker (g.comp e.toRingHom)) a) =
      Ideal.Quotient.mk (RingHom.ker g) (e a) :=
  Ideal.quotientEquiv_mk _ _ _ _ a

private def wholeCutViaCoefficientPresentation {A B T W : Type u}
    [CommRing A] [CommRing B] [CommRing T] [CommRing W]
    (f : A →+* T) (d : A) (e : Localization.Away d ≃+* B) (g : B →+* T)
    (h : (g.comp e.toRingHom).comp (algebraMap A (Localization.Away d)) = f)
    (q : B ⧸ RingHom.ker g ≃+* W) :
    ActualGraphCut.CutAway f d ≃+* W :=
  ((ActualGraphCut.localAffineCutEquiv f d (g.comp e.toRingHom) h).symm.trans
    (rawCoeffEquiv_quotient e g)).trans q

private theorem wholeCutViaCoefficientPresentation_read {A B T W : Type u}
    [CommRing A] [CommRing B] [CommRing T] [CommRing W]
    (f : A →+* T) (d : A) (e : Localization.Away d ≃+* B) (g : B →+* T)
    (h : (g.comp e.toRingHom).comp (algebraMap A (Localization.Away d)) = f)
    (q : B ⧸ RingHom.ker g ≃+* W) (a : A) :
    wholeCutViaCoefficientPresentation f d e g h q
      (algebraMap (ActualGraphCut.Cut f) (ActualGraphCut.CutAway f d) (ActualGraphCut.cutRead f a)) =
    q (Ideal.Quotient.mk (RingHom.ker g) (e (algebraMap A (Localization.Away d) a))) := by
  let E := ActualGraphCut.localAffineCutEquiv f d (g.comp e.toRingHom) h
  change q (rawCoeffEquiv_quotient e g (E.symm
    (algebraMap (ActualGraphCut.Cut f) (ActualGraphCut.CutAway f d) (ActualGraphCut.cutRead f a)))) = _
  have hE := ActualGraphCut.localAffineCutEquiv_original f d (g.comp e.toRingHom) h a
  change E (Ideal.Quotient.mk (RingHom.ker (g.comp e.toRingHom)) (algebraMap A (Localization.Away d) a)) = _ at hE
  rw [← hE, RingEquiv.symm_apply_apply, rawCoeffEquiv_quotient_mk]

variable (K : Type u) [Field K] [CharZero K]

abbrev FirstURawWholeResidualAmbient := MvPolynomial (Fin 4) (FirstUProduct K)

local instance firstURawWholeResidualAmbientRing : CommRing (FirstURawWholeResidualAmbient K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)

def firstURawWholePuCoeff : FirstUProduct K := MvPolynomial.C (oldUPu K)

def firstURawWholePuDen : FirstURawWholeResidualAmbient K := MvPolynomial.C (firstURawWholePuCoeff K)

def firstURawWholePuMap : FirstURawWholeResidualAmbient K →+* FirstUSixthWholeAmbient K :=
  MvPolynomial.map (algebraMap (FirstUProduct K) (firstUProductOriginalPu K))

abbrev FirstURawWholeAmbientPu := Localization.Away (firstURawWholePuDen K)

def firstURawWholeAmbientPuRead : FirstURawWholeResidualAmbient K →+* FirstURawWholeAmbientPu K :=
  algebraMap _ _

omit [CharZero K] in
private theorem firstURawWholeCoeff_isLocalization :
    IsLocalization.Away (firstURawWholePuCoeff K) (firstUProductOriginalPu K) := by
  change IsLocalization.Away (MvPolynomial.C (oldUPu K) : FirstUProduct K)
    (Localization.Away (MvPolynomial.C (oldUPu K) : FirstUProduct K))
  infer_instance

def firstURawWholePuPresentation : FirstURawWholeAmbientPu K ≃+* FirstUSixthWholeAmbient K := by
  letI := firstURawWholeCoeff_isLocalization K
  exact RawAmbientCoeffAway.equiv (S := firstUProductOriginalPu K) (Fin 4) (firstURawWholePuCoeff K)

theorem firstURawWholePuPresentation_reads (a : FirstURawWholeResidualAmbient K) :
    firstURawWholePuPresentation K (firstURawWholeAmbientPuRead K a) = firstURawWholePuMap K a := by
  letI := firstURawWholeCoeff_isLocalization K
  exact RawAmbientCoeffAway.equiv_read (S := firstUProductOriginalPu K) (Fin 4) (firstURawWholePuCoeff K) a

def firstURawWholeDenseRead (flip : Fin 4 → Bool) : FirstURawWholeResidualAmbient K →+* OldUPrincipalV K :=
  (firstURawOnPuDenseRead K flip).comp (firstURawWholePuMap K)

def firstURawWholePuDenseRead (flip : Fin 4 → Bool) : FirstURawWholeAmbientPu K →+* OldUPrincipalV K :=
  (firstURawOnPuDenseRead K flip).comp (firstURawWholePuPresentation K).toRingHom

private theorem firstURawWholePuDense_factor (flip : Fin 4 → Bool) :
    (firstURawWholePuDenseRead K flip).comp (firstURawWholeAmbientPuRead K) = firstURawWholeDenseRead K flip := by
  apply RingHom.ext
  intro a
  change firstURawOnPuDenseRead K flip (firstURawWholePuPresentation K (firstURawWholeAmbientPuRead K a)) =
    firstURawOnPuDenseRead K flip (firstURawWholePuMap K a)
  rw [firstURawWholePuPresentation_reads]

abbrev FirstURawWholeFrameCut (flip : Fin 4 → Bool) :=
  ActualGraphCut.Cut (firstURawWholeDenseRead K flip)

abbrev FirstURawWholeFrameCutPu (flip : Fin 4 → Bool) :=
  ActualGraphCut.CutAway (firstURawWholeDenseRead K flip) (firstURawWholePuDen K)

def firstURawWholeFrameCutPuRead (flip : Fin 4 → Bool) :
    FirstURawWholeResidualAmbient K →+* FirstURawWholeFrameCutPu K flip :=
  (algebraMap (FirstURawWholeFrameCut K flip) (FirstURawWholeFrameCutPu K flip)).comp
    (ActualGraphCut.cutRead (firstURawWholeDenseRead K flip))

def firstURawWholeFrameCutPuEquiv (flip : Fin 4 → Bool) :
    FirstURawWholeFrameCutPu K flip ≃+* SixthActualAlternateLocalization K flip :=
  wholeCutViaCoefficientPresentation (firstURawWholeDenseRead K flip) (firstURawWholePuDen K)
    (firstURawWholePuPresentation K) (firstURawOnPuDenseRead K flip)
    (firstURawWholePuDense_factor K flip) (firstURawOnPuClosureEquiv K flip)

theorem firstURawWholeFrameCutPuEquiv_ambient (flip : Fin 4 → Bool) (a : FirstURawWholeResidualAmbient K) :
    firstURawWholeFrameCutPuEquiv K flip (firstURawWholeFrameCutPuRead K flip a) =
      firstURawOnPuLocalizedRead K flip (firstURawWholePuMap K a) := by
  have h := wholeCutViaCoefficientPresentation_read (firstURawWholeDenseRead K flip) (firstURawWholePuDen K)
    (firstURawWholePuPresentation K) (firstURawOnPuDenseRead K flip)
    (firstURawWholePuDense_factor K flip) (firstURawOnPuClosureEquiv K flip) a
  change firstURawWholeFrameCutPuEquiv K flip (firstURawWholeFrameCutPuRead K flip a) =
    firstURawOnPuClosureEquiv K flip (Ideal.Quotient.mk (RingHom.ker (firstURawOnPuDenseRead K flip))
      (firstURawWholePuPresentation K (firstURawWholeAmbientPuRead K a))) at h
  rw [h, firstURawWholePuPresentation_reads, firstURawOnPuClosure_ambient]

theorem firstURawWholeFrameCutPuEquiv_C (flip : Fin 4 → Bool) (a : FirstUProduct K) :
    firstURawWholeFrameCutPuEquiv K flip (firstURawWholeFrameCutPuRead K flip (MvPolynomial.C a)) =
      algebraMap (OldUPrincipal K) (SixthActualAlternateLocalization K flip)
        (oldUPrincipalRead K (firstURawToChart K a)) := by
  rw [firstURawWholeFrameCutPuEquiv_ambient, firstURawWholePuMap, MvPolynomial.map_C]
  change ReciprocalFrame.localizedRead (universalSixthGraphRatio K) flip
    (MvPolynomial.map (firstUProductPuToSixth K)
      (MvPolynomial.C (algebraMap (FirstUProduct K) (firstUProductOriginalPu K) a))) = _
  rw [MvPolynomial.map_C, ReciprocalFrame.localizedRead_C]
  have h : firstUProductPuToSixth K (algebraMap (FirstUProduct K) (firstUProductOriginalPu K) a) =
      oldUPrincipalRead K (firstURawToChart K a) := by
    unfold firstUProductPuToSixth
    apply IsLocalization.Away.lift_eq
  rw [h]

theorem firstURawWholeFrameCutPuEquiv_X (flip : Fin 4 → Bool) (j : Fin 4) :
    firstURawWholeFrameCutPuEquiv K flip (firstURawWholeFrameCutPuRead K flip (MvPolynomial.X j)) =
      ReciprocalFrame.localizedRead (universalSixthGraphRatio K) flip (MvPolynomial.X j) := by
  rw [firstURawWholeFrameCutPuEquiv_ambient, firstURawWholePuMap, MvPolynomial.map_X]
  change ReciprocalFrame.localizedRead (universalSixthGraphRatio K) flip
    (MvPolynomial.map (firstUProductPuToSixth K) (MvPolynomial.X j)) = _
  rw [MvPolynomial.map_X]

#print axioms firstURawWholePuPresentation_reads
#print axioms firstURawWholeFrameCutPuEquiv
#print axioms firstURawWholeFrameCutPuEquiv_ambient
#print axioms firstURawWholeFrameCutPuEquiv_C
#print axioms firstURawWholeFrameCutPuEquiv_X

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
