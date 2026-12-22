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

section ActualRange
variable {A T W : Type u} [CommRing A] [CommRing T] [CommRing W]
variable (f : A →+* T) (d : A) (q : Localization.Away d →+* W)
variable (h : RingHom.ker f = RingHom.ker (q.comp (algebraMap A (Localization.Away d))))

private def cutRangeRead : ActualGraphCut.Cut f →+* W :=
  (q.comp (algebraMap A (Localization.Away d))).kerLift.comp (Ideal.quotEquivOfEq h).toRingHom

private theorem cutRangeRead_mk (a : A) :
    cutRangeRead f d q h (ActualGraphCut.cutRead f a) = q (algebraMap A (Localization.Away d) a) := by
  change (q.comp (algebraMap A (Localization.Away d))).kerLift
    (Ideal.quotEquivOfEq h (Ideal.Quotient.mk (RingHom.ker f) a)) = _
  rw [Ideal.quotEquivOfEq_mk, RingHom.kerLift_mk, RingHom.comp_apply]

private theorem cutRangeRead_injective : Function.Injective (cutRangeRead f d q h) :=
  (RingHom.kerLift_injective (q.comp (algebraMap A (Localization.Away d)))).comp
    (Ideal.quotEquivOfEq h).injective

private theorem cutRangeRead_unit : IsUnit (cutRangeRead f d q h (ActualGraphCut.cutRead f d)) := by
  rw [cutRangeRead_mk]
  exact IsUnit.map q (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away d) d)

private def cutAwayRangeRead : ActualGraphCut.CutAway f d →+* W :=
  IsLocalization.Away.lift (S := ActualGraphCut.CutAway f d) (g := cutRangeRead f d q h)
    (ActualGraphCut.cutRead f d) (cutRangeRead_unit f d q h)

private theorem cutAwayRangeRead_base (a : ActualGraphCut.Cut f) :
    cutAwayRangeRead f d q h (algebraMap (ActualGraphCut.Cut f) (ActualGraphCut.CutAway f d) a) =
      cutRangeRead f d q h a :=
  IsLocalization.Away.lift_eq (S := ActualGraphCut.CutAway f d) (g := cutRangeRead f d q h)
    (ActualGraphCut.cutRead f d) (cutRangeRead_unit f d q h) a

private theorem cutAwayRangeRead_ambient (a : A) :
    cutAwayRangeRead f d q h (algebraMap (ActualGraphCut.Cut f) (ActualGraphCut.CutAway f d)
      (ActualGraphCut.cutRead f a)) = q (algebraMap A (Localization.Away d) a) := by
  rw [cutAwayRangeRead_base, cutRangeRead_mk]

private theorem cutAwayRangeRead_injective : Function.Injective (cutAwayRangeRead f d q h) := by
  refine (IsLocalization.injective_iff_map_algebraMap_eq
    (Submonoid.powers (ActualGraphCut.cutRead f d)) (cutAwayRangeRead f d q h)).mpr ?_
  intro x y
  constructor
  · exact congrArg (cutAwayRangeRead f d q h)
  · intro he
    rw [cutAwayRangeRead_base, cutAwayRangeRead_base] at he
    exact congrArg (algebraMap (ActualGraphCut.Cut f) (ActualGraphCut.CutAway f d))
      (cutRangeRead_injective f d q h he)

private theorem cutAwayRangeRead_factor :
    (cutAwayRangeRead f d q h).comp (ActualGraphCut.localizationCutMap f d) = q := by
  apply IsLocalization.ringHom_ext (Submonoid.powers d)
  apply RingHom.ext
  intro a
  change cutAwayRangeRead f d q h (ActualGraphCut.localizationCutMap f d (algebraMap A (Localization.Away d) a)) =
    q (algebraMap A (Localization.Away d) a)
  rw [ActualGraphCut.localizationCutMap_read, cutAwayRangeRead_ambient]

private def cutAwayRangeEquiv (hq : Function.Surjective q) :
    ActualGraphCut.CutAway f d ≃+* W :=
  RingEquiv.ofBijective (cutAwayRangeRead f d q h)
    ⟨cutAwayRangeRead_injective f d q h, by
      intro w
      obtain ⟨a, ha⟩ := hq w
      refine ⟨ActualGraphCut.localizationCutMap f d a, ?_⟩
      exact (DFunLike.congr_fun (cutAwayRangeRead_factor f d q h) a).trans ha⟩

private theorem cutAwayRangeEquiv_ambient (hq : Function.Surjective q) (a : A) :
    cutAwayRangeEquiv f d q h hq (algebraMap (ActualGraphCut.Cut f) (ActualGraphCut.CutAway f d)
      (ActualGraphCut.cutRead f a)) = q (algebraMap A (Localization.Away d) a) :=
  cutAwayRangeRead_ambient f d q h a
end ActualRange

variable (K : Type u) [Field K] [CharZero K]

abbrev FirstURawWholeResidualAmbient := MvPolynomial (Fin 4) (FirstUProduct K)

local instance firstURawWholeResidualAmbientRing : CommRing (FirstURawWholeResidualAmbient K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)

local instance firstURawWholeAmbientOnPuRing : CommRing (FirstUSixthWholeAmbient K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := firstUProductOriginalPu K)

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

omit [CharZero K] in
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

def firstURawWholePuRangeMap (flip : Fin 4 → Bool) :
    FirstURawWholeAmbientPu K →+* SixthActualAlternateLocalization K flip :=
  (firstURawOnPuLocalizedRead K flip).comp (firstURawWholePuPresentation K).toRingHom

theorem firstURawWholePuRangeMap_reads (flip : Fin 4 → Bool) (a : FirstURawWholeResidualAmbient K) :
    firstURawWholePuRangeMap K flip (firstURawWholeAmbientPuRead K a) =
      firstURawOnPuLocalizedRead K flip (firstURawWholePuMap K a) := by
  change firstURawOnPuLocalizedRead K flip (firstURawWholePuPresentation K (firstURawWholeAmbientPuRead K a)) = _
  rw [firstURawWholePuPresentation_reads]

private theorem firstURawWholePuRangeMap_kernel (flip : Fin 4 → Bool) :
    RingHom.ker (firstURawWholeDenseRead K flip) =
      RingHom.ker ((firstURawWholePuRangeMap K flip).comp (firstURawWholeAmbientPuRead K)) := by
  have h : (firstURawWholePuRangeMap K flip).comp (firstURawWholeAmbientPuRead K) =
      (firstURawOnPuLocalizedRead K flip).comp (firstURawWholePuMap K) := by
    apply RingHom.ext
    intro a
    exact firstURawWholePuRangeMap_reads K flip a
  rw [h]
  change RingHom.ker ((firstURawOnPuDenseRead K flip).comp (firstURawWholePuMap K)) =
    RingHom.ker ((firstURawOnPuLocalizedRead K flip).comp (firstURawWholePuMap K))
  rw [← RingHom.comap_ker (firstURawOnPuDenseRead K flip) (firstURawWholePuMap K),
    ← RingHom.comap_ker (firstURawOnPuLocalizedRead K flip) (firstURawWholePuMap K),
    firstURawOnPu_same_ambient_kernel]

private theorem firstURawWholePuRangeMap_surjective (flip : Fin 4 → Bool) :
    Function.Surjective (firstURawWholePuRangeMap K flip) := by
  intro t
  obtain ⟨u, hu⟩ := (firstURawOnPuClosureEquiv K flip).surjective t
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (I := RingHom.ker (firstURawOnPuDenseRead K flip)) u
  obtain ⟨b, hb⟩ := (firstURawWholePuPresentation K).surjective a
  refine ⟨b, ?_⟩
  change firstURawOnPuLocalizedRead K flip (firstURawWholePuPresentation K b) = t
  rw [hb, ← firstURawOnPuClosure_ambient, ha]
  exact hu

def firstURawWholeFrameCutPuEquiv (flip : Fin 4 → Bool) :
    FirstURawWholeFrameCutPu K flip ≃+* SixthActualAlternateLocalization K flip :=
  cutAwayRangeEquiv (firstURawWholeDenseRead K flip) (firstURawWholePuDen K) (firstURawWholePuRangeMap K flip)
    (firstURawWholePuRangeMap_kernel K flip) (firstURawWholePuRangeMap_surjective K flip)

theorem firstURawWholeFrameCutPuEquiv_ambient (flip : Fin 4 → Bool) (a : FirstURawWholeResidualAmbient K) :
    firstURawWholeFrameCutPuEquiv K flip (firstURawWholeFrameCutPuRead K flip a) =
      firstURawOnPuLocalizedRead K flip (firstURawWholePuMap K a) :=
  (cutAwayRangeEquiv_ambient (firstURawWholeDenseRead K flip) (firstURawWholePuDen K)
    (firstURawWholePuRangeMap K flip) (firstURawWholePuRangeMap_kernel K flip)
    (firstURawWholePuRangeMap_surjective K flip) a).trans (firstURawWholePuRangeMap_reads K flip a)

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
