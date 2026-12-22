import D5ActualIndependentOldZeroCartanCover
import D5ActualIndependentOldOriginPullbackCompare
import HROriginalKMNativeFreePolynomialBaseChange
import HROriginalKMOldSixthPuHPolynomial
import D5GeoKMNamedPrincipalLocalizationPushout

/-! On the last original open the actual old Cartan-origin fibre is
the standard localization of an affine plane at the literal specialized
Pu·H. Preserve the original open and origin-field projections. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas HROriginalKMSixChartSurfaceRingDiagram
open HROriginalKMOriginalCartanBase HROriginalKMPrincipalRingScheme HROriginalKMNativeSpecPushout
open HROriginalSecondChartOriginalSurface HROriginalKMSixthPuHPolynomial HROriginalKMMarkedAffineProduct
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.NamedPrincipalBaseChange
universe u
variable (K : Type u) [Field K]

abbrev OriginalOldOriginSixthRaw := MvPolynomial Bool K

def oldOriginSixthSpecialize : OriginalSixthPolynomial K →+* OriginalOldOriginSixthRaw K :=
  MvPolynomial.map (originalCartanOrigin K)

def oldOriginSixthPuH : OriginalOldOriginSixthRaw K :=
  oldOriginSixthSpecialize K (oldSixthPuHDenominator K)

abbrev OriginalOldOriginSixthOpen := Localization.Away (oldOriginSixthPuH K)

local instance originalOriginSixthRing : CommRing (OriginalOldOriginSixthOpen K) :=
  inferInstanceAs (CommRing (Localization.Away (oldOriginSixthPuH K)))

local instance originalOriginSixthOldRing : CommRing (OldSixthPuHPolynomialRing K) :=
  inferInstanceAs (CommRing (Localization.Away (oldSixthPuHDenominator K)))

def oldOriginSixthFieldRead : K →+* OriginalOldOriginSixthOpen K :=
  (algebraMap (OriginalOldOriginSixthRaw K) (OriginalOldOriginSixthOpen K)).comp MvPolynomial.C

def oldOriginSixthOldRead : OldSixthPuHPolynomialRing K →+* OriginalOldOriginSixthOpen K :=
  localizeAlong (oldOriginSixthSpecialize K) (oldSixthPuHDenominator K)

def oldOriginSixthOldReadCat : CommRingCat.of (OldSixthPuHPolynomialRing K) ⟶
    CommRingCat.of (OriginalOldOriginSixthOpen K) :=
  CommRingCat.ofHom (oldOriginSixthOldRead K)

theorem oldOriginSixthPolynomial_isPushout :
    IsPushout (CommRingCat.ofHom (originalCartanOrigin K)) (CommRingCat.ofHom (oldSixthPuHBaseScalar K))
      (CommRingCat.ofHom (oldOriginSixthFieldRead K)) (oldOriginSixthOldReadCat K) := by
  have P : IsPushout (CommRingCat.ofHom (MvPolynomial.C : OriginalParameters K →+* OriginalSixthPolynomial K))
      (CommRingCat.ofHom (originalCartanOrigin K)) (CommRingCat.ofHom (oldOriginSixthSpecialize K))
      (CommRingCat.ofHom (MvPolynomial.C : K →+* OriginalOldOriginSixthRaw K)) :=
    freePolynomial_baseChange_isPushout Bool (originalCartanOrigin K)
  have Q : IsPushout (principalBase (oldSixthPuHDenominator K))
      (CommRingCat.ofHom (oldOriginSixthSpecialize K))
      (oldOriginSixthOldReadCat K)
      (principalTarget (oldOriginSixthSpecialize K) (oldSixthPuHDenominator K)) :=
    principalLocalization_isPushout (oldOriginSixthSpecialize K) (oldSixthPuHDenominator K)
  have h := (P.paste_horiz Q).flip
  simpa only [principalBase, principalTarget, oldSixthPuHBaseScalar, oldOriginSixthFieldRead,
    ← CommRingCat.ofHom_comp] using h

variable [CharZero K]

def oldOriginSixthOpenRead : OldUPrincipal K →+* OriginalOldOriginSixthOpen K :=
  (oldOriginSixthOldRead K).comp (oldSixthPuHPolynomialEquiv K).toRingHom

theorem oldOriginSixthAffine_isPushout :
    IsPushout (CommRingCat.ofHom (originalCartanOrigin K))
      (CommRingCat.ofHom ((originalSixthSurfaceScalar K).comp (originalBToSurface K)))
      (CommRingCat.ofHom (oldOriginSixthFieldRead K)) (CommRingCat.ofHom (oldOriginSixthOpenRead K)) :=
  (originalOrigin_reindex_pushout_left (oldSixthPuHPolynomialEquiv K)
    ((originalSixthSurfaceScalar K).comp (originalBToSurface K)) (oldSixthPuHBaseScalar K)
    (originalCartanOrigin K) (oldOriginSixthOldRead K) (oldOriginSixthFieldRead K)
    (oldOriginSixthPolynomial_isPushout K).flip (oldSixthPuHPolynomialEquiv_exact_Cartan K)).flip

def oldOriginSixthOpenToOld :
    Spec (CommRingCat.of (OriginalOldOriginSixthOpen K)) ⟶ Spec (originalSixChartRing K none) :=
  exactSpecMap (oldOriginSixthOpenRead K)

def oldOriginSixthOpenToField :
    Spec (CommRingCat.of (OriginalOldOriginSixthOpen K)) ⟶ Spec (CommRingCat.of K) :=
  exactSpecMap (oldOriginSixthFieldRead K)

theorem oldOriginSixthOpen_isPullback :
    IsPullback (oldOriginSixthOpenToOld K) (oldOriginSixthOpenToField K)
      (independentOldWireSixIncl K none ≫ independentOldRawWireProjection K ≫
        exactSpecMap (originalBToSurface K)) (exactSpecMap (originalCartanOrigin K)) := by
  rw [← Category.assoc, independentOldWireSixIncl_reads]
  have h := nativeSpec_of_ring_pushout (oldOriginSixthAffine_isPushout K)
  simpa only [oldOriginSixthOpenToOld, oldOriginSixthOpenToField, exactSpecMap, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, originalSixChartScalar] using h

def independentOldZeroSixthOpenIso :
    independentOldZeroCartanChart K none ≅ Spec (CommRingCat.of (OriginalOldOriginSixthOpen K)) :=
  originalOrigin_samePullbackIso (independentOldZeroCartanChart_overCartan K none) (oldOriginSixthOpen_isPullback K)

theorem independentOldZeroSixthOpenIso_reads_old :
    (independentOldZeroSixthOpenIso K).hom ≫ oldOriginSixthOpenToOld K =
      independentOldZeroCartanChartToOld K none :=
  originalOrigin_samePullbackIso_fst _ _

theorem independentOldZeroSixthOpenIso_reads_originField :
    (independentOldZeroSixthOpenIso K).hom ≫ oldOriginSixthOpenToField K =
      independentOldZeroCartanChartToBase K none ≫ exactSpecMap (originalWireZeroCartanConstant K) :=
  originalOrigin_samePullbackIso_snd _ _

#print axioms oldOriginSixthPolynomial_isPushout
#print axioms oldOriginSixthAffine_isPushout
#print axioms oldOriginSixthOpen_isPullback
#print axioms independentOldZeroSixthOpenIso_reads_old
#print axioms independentOldZeroSixthOpenIso_reads_originField
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
