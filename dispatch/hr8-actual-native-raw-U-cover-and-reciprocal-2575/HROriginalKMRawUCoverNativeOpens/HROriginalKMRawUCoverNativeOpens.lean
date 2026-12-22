import HROriginalKMPrincipalRingScheme
import HROriginalKMSixChartSurfaceRingDiagram
import D5GeoKMUniversalOriginalWholeRawUSixthPu
import D5GeoKMUniversalOriginalRawWholeFramesFirstRatioTransition

/-! The two actual open legs out of a whole original raw u-frame:
D(Pu) enters the corresponding actual sixth alternate chart; D(V)
crosses the original reciprocal first frame. No denominator is used
to replace the whole raw frame itself. -/

open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMRawUCoverNativeOpens

open HROriginalKMPrincipalRingScheme HROriginalKMSixChartSurfaceRingDiagram
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (f : Fin 4 → Bool)

abbrev actualRawUPuChart : Scheme.{u} :=
  Spec (CommRingCat.of (SixthActualAlternateLocalization K (actualSixthRelativeFrameFlip f)))

abbrev actualRawUVChart : Scheme.{u} :=
  Spec (CommRingCat.of (OriginalRawUWholeFirstRatioCut K f))

abbrev actualRawVFirstOpenChart : Scheme.{u} :=
  Spec (CommRingCat.of (OriginalRawVWholeFirstRatioCut K f))

def actualRawUPuIncl : actualRawUPuChart K f ⟶ originalRawFrameClosureSpec K false f :=
  exactSpecMap (originalWholeRawUSixthPuRead K f)

theorem actualRawUPuIncl_open : IsOpenImmersion (actualRawUPuIncl K f) :=
  exactSpec_principalOpen _ _ (originalWholeRawUSixthPuEquiv K f) rfl

theorem actualRawUPuIncl_range :
    Set.range (actualRawUPuIncl K f).base =
      ((PrimeSpectrum.basicOpen (originalWholeRawUSixthPuMark K f)) :
        Set (PrimeSpectrum (OriginalRawFrameClosureRing K false f))) :=
  exactSpec_principalRange _ _ (originalWholeRawUSixthPuEquiv K f) rfl

def actualRawUPuToSixth : actualRawUPuChart K f ⟶ Spec (originalSixChartRing K none) :=
  exactSpecMap (algebraMap (OldUPrincipal K) (SixthActualAlternateLocalization K (actualSixthRelativeFrameFlip f)))

theorem actualRawUPuToSixth_open : IsOpenImmersion (actualRawUPuToSixth K f) :=
  IsOpenImmersion.of_isLocalization (S := SixthActualAlternateLocalization K (actualSixthRelativeFrameFlip f))
    (sixthActualAlternateDenominator K (actualSixthRelativeFrameFlip f))

def actualRawUVmark : OriginalRawFrameClosureRing K false f :=
  ActualGraphCut.cutRead (firstOriginalUFrameCommon_read K f) (originalRawWholeFirstRatio K)

def actualRawVFirstOpenMark : OriginalRawFrameClosureRing K true f :=
  ActualGraphCut.cutRead (firstOriginalVFrameCommon_read K f) (originalRawWholeFirstRatio K)

def actualRawUVRingRead : OriginalRawFrameClosureRing K false f →+* OriginalRawUWholeFirstRatioCut K f :=
  (originalRawUWholeFirstRatioCutEquiv K f).symm.toRingHom.comp
    (algebraMap (OriginalRawFrameClosureRing K false f) (Localization.Away (actualRawUVmark K f)))

def actualRawVFirstOpenRead : OriginalRawFrameClosureRing K true f →+* OriginalRawVWholeFirstRatioCut K f :=
  (originalRawVWholeFirstRatioCutEquiv K f).symm.toRingHom.comp
    (algebraMap (OriginalRawFrameClosureRing K true f) (Localization.Away (actualRawVFirstOpenMark K f)))

def actualRawUVIncl : actualRawUVChart K f ⟶ originalRawFrameClosureSpec K false f :=
  exactSpecMap (actualRawUVRingRead K f)

def actualRawUVToV : actualRawUVChart K f ⟶ originalRawFrameClosureSpec K true f :=
  (exactSpecRingEquiv (originalRawWholeFirstRatioTransition K f).symm).hom ≫ exactSpecMap (actualRawVFirstOpenRead K f)

theorem actualRawUVIncl_open : IsOpenImmersion (actualRawUVIncl K f) :=
  exactSpec_principalOpen _ _ (originalRawUWholeFirstRatioCutEquiv K f).symm rfl

theorem actualRawUVIncl_range :
    Set.range (actualRawUVIncl K f).base =
      ((PrimeSpectrum.basicOpen (actualRawUVmark K f)) : Set (PrimeSpectrum (OriginalRawFrameClosureRing K false f))) :=
  exactSpec_principalRange _ _ (originalRawUWholeFirstRatioCutEquiv K f).symm rfl

theorem actualRawUVToV_open : IsOpenImmersion (actualRawUVToV K f) := by
  unfold actualRawUVToV
  letI := exactSpec_principalOpen _ _ (originalRawVWholeFirstRatioCutEquiv K f).symm (by
    rfl : (originalRawVWholeFirstRatioCutEquiv K f).symm.toRingHom.comp
      (algebraMap (OriginalRawFrameClosureRing K true f) (Localization.Away (actualRawVFirstOpenMark K f))) =
      actualRawVFirstOpenRead K f)
  infer_instance

#print axioms actualRawUPuIncl_open
#print axioms actualRawUPuIncl_range
#print axioms actualRawUPuToSixth_open
#print axioms actualRawUVIncl_open
#print axioms actualRawUVIncl_range
#print axioms actualRawUVToV_open

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMRawUCoverNativeOpens
