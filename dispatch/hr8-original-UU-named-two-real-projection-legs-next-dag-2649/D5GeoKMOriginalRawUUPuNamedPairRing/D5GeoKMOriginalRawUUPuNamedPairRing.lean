import D5GeoKMOriginalRawUUPuPairCartan
import D5GeoKMTwoAwayLiteralProduct
import D5GeoKMOriginalRawUUPuNamedLocalization
import HROriginalKMSixChartSurfaceRingDiagram

/-! Both actual raw u/pu restrictions are identified with the exact
named ring overlap used by the six native charts: (none,none) on
the complement-covering branch, and (none,some i) on the genuine
old reciprocal branch. All identifications read the named legs,
not just rings abstractly isomorphic to them. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open HROriginalKMSixChartSurfaceRingDiagram
universe u
variable (K : Type u) [Field K] [CharZero K]

def originalRawUUPuPairToNamedRing (f g : Fin 4 → Bool) :
    OriginalRawUUPuPairRing K f g ≃+* OriginalRawUUPuNamedRing K f g :=
  (originalRawUUPuPairToRatio K f g).trans ((ReciprocalFrame.PairAway.toCoefficientPair
    (universalSixthGraphRatio K) (actualSixthRelativeFrameFlip f) (actualSixthRelativeFrameFlip g)).trans
      (HROriginalKMTwoAway.twiceMulEquiv (sixthActualAlternateDenominator K (actualSixthRelativeFrameFlip f))
        (sixthActualAlternateDenominator K (actualSixthRelativeFrameFlip g))))

theorem originalRawUUPuPairToNamedRing_base (f g : Fin 4 → Bool) (a : OldUPrincipal K) :
    originalRawUUPuPairToNamedRing K f g (originalRawUUPuPairBase K f g a) =
      algebraMap (OldUPrincipal K) (OriginalRawUUPuNamedRing K f g) a := by
  let x := universalSixthGraphRatio K
  let p := actualSixthRelativeFrameFlip f
  let q := actualSixthRelativeFrameFlip g
  change HROriginalKMTwoAway.twiceMulEquiv (sixthActualAlternateDenominator K p)
    (sixthActualAlternateDenominator K q) (ReciprocalFrame.PairAway.toCoefficientPair x p q
      (originalRawUUPuPairToRatio K f g (originalRawUUPuPairBase K f g a))) = _
  rw [originalRawUUPuPairToRatio_base, ReciprocalFrame.PairAway.toCoefficientPair_base]
  exact HROriginalKMTwoAway.twiceMulEquiv_base (sixthActualAlternateDenominator K p)
    (sixthActualAlternateDenominator K q) a

def originalRawUUPuToNamedSixSelfEquiv (f g : Fin 4 → Bool)
    (h : originalRawSixthBoundaryFrame f ∧ originalRawSixthBoundaryFrame g) :
    OriginalRawUUPuPairRing K f g ≃+* originalSixPairRing K none none :=
  (originalRawUUPuPairToNamedRing K f g).trans (originalRawUUPuNamedWholeEquiv K f g h)

theorem originalRawUUPuToNamedSixSelf_reads (f g : Fin 4 → Bool)
    (h : originalRawSixthBoundaryFrame f ∧ originalRawSixthBoundaryFrame g) (a : OldUPrincipal K) :
    originalRawUUPuToNamedSixSelfEquiv K f g h (originalRawUUPuPairBase K f g a) =
      (originalSixPairFstRing K none none).hom a := by
  change originalRawUUPuNamedWholeEquiv K f g h
    (originalRawUUPuPairToNamedRing K f g (originalRawUUPuPairBase K f g a)) = a
  rw [originalRawUUPuPairToNamedRing_base, originalRawUUPuNamedWholeEquiv_base]

def originalRawUUPuToNamedSixMixedEquiv (f g : Fin 4 → Bool) (i : Fin 5)
    (h : ¬ (originalRawSixthBoundaryFrame f ∧ originalRawSixthBoundaryFrame g)) :
    OriginalRawUUPuPairRing K f g ≃+* originalSixPairRing K none (some i) :=
  (originalRawUUPuPairToNamedRing K f g).trans (originalRawUUPuNamedReciprocalEquiv K f g h)

theorem originalRawUUPuToNamedSixMixed_reads (f g : Fin 4 → Bool) (i : Fin 5)
    (h : ¬ (originalRawSixthBoundaryFrame f ∧ originalRawSixthBoundaryFrame g)) (a : OldUPrincipal K) :
    originalRawUUPuToNamedSixMixedEquiv K f g i h (originalRawUUPuPairBase K f g a) =
      (originalSixPairFstRing K none (some i)).hom a := by
  change originalRawUUPuNamedReciprocalEquiv K f g h
    (originalRawUUPuPairToNamedRing K f g (originalRawUUPuPairBase K f g a)) =
      exactSixthVToOldVDenseU K (oldUPrincipalVRead K a)
  rw [originalRawUUPuPairToNamedRing_base, originalRawUUPuNamedReciprocalEquiv_base]

theorem originalRawUUPuToNamedSixMixed_reads_reversed (f g : Fin 4 → Bool) (i : Fin 5)
    (h : ¬ (originalRawSixthBoundaryFrame f ∧ originalRawSixthBoundaryFrame g)) (a : OldUPrincipal K) :
    originalRawUUPuToNamedSixMixedEquiv K f g i h (originalRawUUPuPairBase K f g a) =
      (originalSixPairSndRing K (some i) none).hom a :=
  originalRawUUPuToNamedSixMixed_reads K f g i h a

theorem originalRawUUPuToNamedSixMixed_symm_reads (f g : Fin 4 → Bool) (i : Fin 5)
    (h : ¬ (originalRawSixthBoundaryFrame f ∧ originalRawSixthBoundaryFrame g)) (a : OldUPrincipal K) :
    (originalRawUUPuToNamedSixMixedEquiv K f g i h).symm ((originalSixPairFstRing K none (some i)).hom a) =
      originalRawUUPuPairBase K f g a := by
  let e := originalRawUUPuToNamedSixMixedEquiv K f g i h
  exact ((congrArg e.symm (originalRawUUPuToNamedSixMixed_reads K f g i h a)).symm).trans
    (e.symm_apply_apply (originalRawUUPuPairBase K f g a))

#print axioms originalRawUUPuPairToNamedRing_base
#print axioms originalRawUUPuToNamedSixSelf_reads
#print axioms originalRawUUPuToNamedSixMixed_reads
#print axioms originalRawUUPuToNamedSixMixed_reads_reversed
#print axioms originalRawUUPuToNamedSixMixed_symm_reads

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
