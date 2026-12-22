import HROriginalKMRawAmbientFiveFlip
import HROriginalKMPublishedRawFrameCompletedSpec
import HROriginalKMOriginalRawGraphChartOverPolynomial
import HROriginalKMAffineSpecRead

/-! The actual original graph quotient in each of the 32 before-wire
charts is generated over the original wire Surface by the five literal
ratio classes. This descends the verified old polynomial projection
through the *same* wire quotient and nothing is re-localized. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawFiveGenerators
open W4Universal UniversalResidual RawProjectiveMixedSwitch
open HROriginalRawAmbientFiveFlip HROriginalRawAmbientFiveEquiv HROriginalKMRawOriginalBaseOverlap
open HROriginalKMOriginalRawAmbientOverPolynomial HROriginalKMPrincipalRingScheme HROriginalKMAffineSpecRead
open HROriginalPublishedRawFrameCompletedSpec HROriginalKMRawAllExactPullbacks
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance genWholeRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance genDenseRing : CommRing (OldVDenseU K) :=
  inferInstanceAs (CommRing (Localization.Away (gCoeff K (MvPolynomial.X none))))
local instance genCutRing (a : OriginalPublishedFrameIndex) : CommRing (OriginalRawFrameClosureRing K a.1 a.2) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K a.1 a.2))

def rawOriginalQuotientRead (a : OriginalPublishedFrameIndex) :
    FirstOriginalReciprocalRawFour K →+* OriginalRawFrameClosureRing K a.1 a.2 :=
  ActualGraphCut.cutRead (wholeRawSameSideBaseDense K a.1 a.2)

def rawOriginalWireQuotient :
    HROriginalWireBase.Raw K →+* HROriginalWireBase.Surface K :=
  Ideal.Quotient.mk (HROriginalWireBase.EquationIdeal K)

theorem rawOriginalQuotientRead_base (a : OriginalPublishedFrameIndex) :
    (rawOriginalQuotientRead K a).comp (originalRawAmbientBaseRead K) =
      (publishedRawFrameWireScalar K a).comp (rawOriginalWireQuotient K) := by
  have h := originalRawGraphChart_over_polynomial K a.1 a.2
  change exactSpecMap (rawOriginalQuotientRead K a) ≫ exactSpecMap (originalRawAmbientBaseRead K) =
    exactSpecMap (publishedRawFrameWireScalar K a) ≫ exactSpecMap (rawOriginalWireQuotient K) at h
  have e : Spec.map (CommRingCat.ofHom ((rawOriginalQuotientRead K a).comp (originalRawAmbientBaseRead K))) =
      Spec.map (CommRingCat.ofHom ((publishedRawFrameWireScalar K a).comp (rawOriginalWireQuotient K))) := by
    simpa only [exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp] using h
  exact congrArg (fun g => g.hom) (nativeSpecMap_injective e)

def rawOriginalOldFiveRead (a : OriginalPublishedFrameIndex) :
    MvPolynomial (Option (Fin 4)) (HROriginalWireBase.Surface K) →+* OriginalRawFrameClosureRing K a.1 a.2 :=
  MvPolynomial.eval₂Hom (publishedRawFrameWireScalar K a) (fun j =>
    rawOriginalQuotientRead K a (ambientMarkedSlot K j))

theorem rawOriginalOldFiveRead_C (a : OriginalPublishedFrameIndex) :
    (rawOriginalOldFiveRead K a).comp MvPolynomial.C = publishedRawFrameWireScalar K a := by
  apply RingHom.ext
  intro x
  exact MvPolynomial.eval₂Hom_C _ _ _

theorem rawOriginalOldFiveRead_X (a : OriginalPublishedFrameIndex) (j : Option (Fin 4)) :
    rawOriginalOldFiveRead K a (MvPolynomial.X j) = rawOriginalQuotientRead K a (ambientMarkedSlot K j) :=
  MvPolynomial.eval₂Hom_X' _ _ _

theorem rawOriginalOldFiveRead_polynomial (a : OriginalPublishedFrameIndex) :
    (rawOriginalOldFiveRead K a).comp (MvPolynomial.map (rawOriginalWireQuotient K)) =
      (rawOriginalQuotientRead K a).comp (originalRawAmbientMarkedFiveEquiv K).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro t
    change rawOriginalOldFiveRead K a (MvPolynomial.map (rawOriginalWireQuotient K) (MvPolynomial.C t)) =
      rawOriginalQuotientRead K a (originalRawAmbientMarkedFiveEquiv K (MvPolynomial.C t))
    rw [MvPolynomial.map_C, originalRawAmbientMarkedFive_base]
    exact (DFunLike.congr_fun (rawOriginalOldFiveRead_C K a) (rawOriginalWireQuotient K t)).trans
      (DFunLike.congr_fun (rawOriginalQuotientRead_base K a) t).symm
  · intro j
    change rawOriginalOldFiveRead K a (MvPolynomial.map (rawOriginalWireQuotient K) (MvPolynomial.X j)) =
      rawOriginalQuotientRead K a (originalRawAmbientMarkedFiveEquiv K (MvPolynomial.X j))
    rw [MvPolynomial.map_X, rawOriginalOldFiveRead_X, ambientMarkedSlot_reads]

theorem rawOriginalOldFiveRead_surj (a : OriginalPublishedFrameIndex) :
    Function.Surjective (rawOriginalOldFiveRead K a) := by
  have hq : Function.Surjective (rawOriginalQuotientRead K a) := Ideal.Quotient.mk_surjective
  intro x
  obtain ⟨y, hy⟩ := (hq.comp (originalRawAmbientMarkedFiveEquiv K).surjective) x
  exact ⟨MvPolynomial.map (rawOriginalWireQuotient K) y,
    (DFunLike.congr_fun (rawOriginalOldFiveRead_polynomial K a) y).trans hy⟩

#print axioms rawOriginalQuotientRead_base
#print axioms rawOriginalOldFiveRead_C
#print axioms rawOriginalOldFiveRead_X
#print axioms rawOriginalOldFiveRead_polynomial
#print axioms rawOriginalOldFiveRead_surj
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawFiveGenerators
