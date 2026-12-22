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

open HROriginalKMPrincipalRingScheme HROriginalKMSixChartSurfaceRingDiagram W4Universal
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (f : Fin 4 → Bool)

-- Use literally the same ambient, localization and quotient instances as
-- the validated raw-ring producers. Do not ask synthesis to normalize the
-- whole KM chain to find them.
local instance rawNativeWholeAmbientRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance rawNativeDenseRing : CommRing (OldVDenseU K) :=
  inferInstanceAs (CommRing (Localization.Away (gCoeff K (MvPolynomial.X none))))
local instance rawNativeWholeClosureRing (s : Bool) (g : Fin 4 → Bool) :
    CommRing (OriginalRawFrameClosureRing K s g) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K s g))
local instance rawNativeFirstOpenRing : CommRing (OriginalRawWholeFirstRatioOpen K) :=
  inferInstanceAs (CommRing (Localization.Away (originalRawWholeFirstRatio K)))
local instance rawNativeUFirstCutRing (g : Fin 4 → Bool) :
    CommRing (OriginalRawUWholeFirstRatioCut K g) :=
  Ideal.Quotient.commRing (RingHom.ker (originalRawUWholeFirstRatioDense K g))
local instance rawNativeVFirstCutRing (g : Fin 4 → Bool) :
    CommRing (OriginalRawVWholeFirstRatioCut K g) :=
  Ideal.Quotient.commRing (RingHom.ker (originalRawVWholeFirstRatioDense K g))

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

theorem actualRawUPuToSixth_open : IsOpenImmersion (actualRawUPuToSixth K f) := by
  let d := ReciprocalFrame.flipDenominator (universalSixthGraphRatio K) (actualSixthRelativeFrameFlip f)
  letI : IsLocalization.Away d (Localization.Away d) := inferInstance
  change IsOpenImmersion (exactSpecMap (algebraMap (OldUPrincipal K) (Localization.Away d)))
  exact IsOpenImmersion.of_isLocalization (S := Localization.Away d) d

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
  let i : actualRawVFirstOpenChart K f ⟶ originalRawFrameClosureSpec K true f :=
    exactSpecMap (actualRawVFirstOpenRead K f)
  letI : IsOpenImmersion i := exactSpec_principalOpen
    (actualRawVFirstOpenRead K f) (actualRawVFirstOpenMark K f)
    (originalRawVWholeFirstRatioCutEquiv K f).symm rfl
  change IsOpenImmersion ((exactSpecRingEquiv (originalRawWholeFirstRatioTransition K f).symm).hom ≫ i)
  infer_instance

#print axioms actualRawUPuIncl_open
#print axioms actualRawUPuIncl_range
#print axioms actualRawUPuToSixth_open
#print axioms actualRawUVIncl_open
#print axioms actualRawUVIncl_range
#print axioms actualRawUVToV_open

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMRawUCoverNativeOpens
