import D5GeoKMReciprocalFramePairCommon
import D5GeoKMOriginalRawUUPuPairUnit
import HROriginalKMAwayPresentation
import D5ActualKMUniversalSixthBaseFlat

/-! The two actual raw u/pu pair rings, with no earlier V inversion,
are canonically equivalent through the two original alternate
denominators. The actual comparison reads all coefficients in the
one named sixth ring and therefore the original marked Cartan B. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

universe u
variable (K : Type u) [Field K] [CharZero K]

abbrev OriginalRawUUPuPairRing (f g : Fin 4 → Bool) := Localization.Away (originalRawUUPuPairMark K f g)

private def originalRawUUPuPairToRatio (f g : Fin 4 → Bool) :
    OriginalRawUUPuPairRing K f g ≃+* ReciprocalFrame.PairAway.RatioCut
      (universalSixthGraphRatio K) (actualSixthRelativeFrameFlip f) (actualSixthRelativeFrameFlip g) :=
  HROriginalKMAwayPresentation.transportAway
    (RingEquiv.refl (SixthActualAlternateLocalization K (actualSixthRelativeFrameFlip f)))
    (originalRawUUPuPairMark K f g)
    (ReciprocalFrame.PairAway.mark (universalSixthGraphRatio K)
      (actualSixthRelativeFrameFlip f) (actualSixthRelativeFrameFlip g))
    (originalRawUUPuPairMark_read K f g)

private theorem originalRawUUPuPairToRatio_read (f g : Fin 4 → Bool)
    (z : SixthActualAlternateLocalization K (actualSixthRelativeFrameFlip f)) :
    originalRawUUPuPairToRatio K f g
      (algebraMap (SixthActualAlternateLocalization K (actualSixthRelativeFrameFlip f)) (OriginalRawUUPuPairRing K f g) z) =
    algebraMap (SixthActualAlternateLocalization K (actualSixthRelativeFrameFlip f))
      (ReciprocalFrame.PairAway.RatioCut (universalSixthGraphRatio K)
        (actualSixthRelativeFrameFlip f) (actualSixthRelativeFrameFlip g)) z :=
  HROriginalKMAwayPresentation.transportAway_read
    (RingEquiv.refl (SixthActualAlternateLocalization K (actualSixthRelativeFrameFlip f)))
    (originalRawUUPuPairMark K f g)
    (ReciprocalFrame.PairAway.mark (universalSixthGraphRatio K)
      (actualSixthRelativeFrameFlip f) (actualSixthRelativeFrameFlip g))
    (originalRawUUPuPairMark_read K f g) z

def originalRawUUPuPairBase (f g : Fin 4 → Bool) : OldUPrincipal K →+* OriginalRawUUPuPairRing K f g :=
  (algebraMap (SixthActualAlternateLocalization K (actualSixthRelativeFrameFlip f)) (OriginalRawUUPuPairRing K f g)).comp
    (algebraMap (OldUPrincipal K) (SixthActualAlternateLocalization K (actualSixthRelativeFrameFlip f)))

def originalRawUUPuPairEquiv (f g : Fin 4 → Bool) : OriginalRawUUPuPairRing K f g ≃+* OriginalRawUUPuPairRing K g f :=
  (originalRawUUPuPairToRatio K f g).trans ((ReciprocalFrame.PairAway.ratioPairSwitch (universalSixthGraphRatio K)
    (actualSixthRelativeFrameFlip f) (actualSixthRelativeFrameFlip g)).trans (originalRawUUPuPairToRatio K g f).symm)

private theorem originalRawUUPuPairToRatio_base (f g : Fin 4 → Bool) (a : OldUPrincipal K) :
    originalRawUUPuPairToRatio K f g (originalRawUUPuPairBase K f g a) =
      ReciprocalFrame.PairAway.ratioPairBase (universalSixthGraphRatio K)
        (actualSixthRelativeFrameFlip f) (actualSixthRelativeFrameFlip g) a :=
  originalRawUUPuPairToRatio_read K f g
    (algebraMap (OldUPrincipal K) (SixthActualAlternateLocalization K (actualSixthRelativeFrameFlip f)) a)

theorem originalRawUUPuPairEquiv_base (f g : Fin 4 → Bool) (a : OldUPrincipal K) :
    originalRawUUPuPairEquiv K f g (originalRawUUPuPairBase K f g a) = originalRawUUPuPairBase K g f a := by
  change (originalRawUUPuPairToRatio K g f).symm (ReciprocalFrame.PairAway.ratioPairSwitch (universalSixthGraphRatio K)
    (actualSixthRelativeFrameFlip f) (actualSixthRelativeFrameFlip g)
    (originalRawUUPuPairToRatio K f g (originalRawUUPuPairBase K f g a))) = originalRawUUPuPairBase K g f a
  rw [originalRawUUPuPairToRatio_base, ReciprocalFrame.PairAway.ratioPairSwitch_base,
    ← originalRawUUPuPairToRatio_base K g f a, RingEquiv.symm_apply_apply]

def originalRawUUPuPairCartan (f g : Fin 4 → Bool) : MvPolynomial (Fin 5) K →+* OriginalRawUUPuPairRing K f g :=
  (originalRawUUPuPairBase K f g).comp (oldUPuBScalar K)

theorem originalRawUUPuPairEquiv_Cartan (f g : Fin 4 → Bool) :
    (originalRawUUPuPairEquiv K f g).toRingHom.comp (originalRawUUPuPairCartan K f g) =
      originalRawUUPuPairCartan K g f := by
  apply RingHom.ext
  intro b
  exact originalRawUUPuPairEquiv_base K f g (oldUPuBScalar K b)

theorem originalRawUUPuPairEquiv_symm_Cartan (f g : Fin 4 → Bool) :
    (originalRawUUPuPairEquiv K f g).symm.toRingHom.comp (originalRawUUPuPairCartan K g f) =
      originalRawUUPuPairCartan K f g := by
  apply RingHom.ext
  intro b
  apply (originalRawUUPuPairEquiv K f g).injective
  change originalRawUUPuPairEquiv K f g ((originalRawUUPuPairEquiv K f g).symm
    (originalRawUUPuPairCartan K g f b)) = originalRawUUPuPairEquiv K f g (originalRawUUPuPairCartan K f g b)
  rw [RingEquiv.apply_symm_apply]
  exact (DFunLike.congr_fun (originalRawUUPuPairEquiv_Cartan K f g) b).symm

#print axioms originalRawUUPuPairEquiv_base
#print axioms originalRawUUPuPairEquiv_Cartan
#print axioms originalRawUUPuPairEquiv_symm_Cartan

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
