import D5GeoKMUniversalFirstFullWireOverlapMaps
import D5GeoKMUniversalFirstActualUCutEquiv

/-! The full first u-wire reciprocal localization is the localization
of the actual original C_u at V. This pins the literal original A
generator, not just the abstract ring isomorphism. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
universe u
variable (K : Type u) [Field K]

abbrev FullFirstOldUReciprocal := Localization.Away (oldUCoeff K (oldUV K))

private theorem fullFirstUCut_ratio_map :
    actualFirstUCutEquiv K (fullFirstURatio K) = oldUCoeff K (oldUV K) := by
  change firstUProductCutToChart K (firstUProductCutRead K (MvPolynomial.C (oldUV K))) = _
  rw [firstUProductCutToChart_read, firstURawToChart_C]

private theorem fullFirstUCut_localizer_transport :
    (Submonoid.powers (fullFirstURatio K)).map (actualFirstUCutEquiv K).toMonoidHom =
      Submonoid.powers (oldUCoeff K (oldUV K)) := by
  rw [Submonoid.map_powers]
  exact congrArg Submonoid.powers (fullFirstUCut_ratio_map K)

private def fullFirstAwayTransport {R P : Type u} [CommRing R] [CommRing P]
    (e : R ≃+* P) (x : R) (y : P)
    (h : (Submonoid.powers x).map e.toMonoidHom = Submonoid.powers y) :
    Localization.Away x ≃+* Localization.Away y :=
  IsLocalization.ringEquivOfRingEquiv (M := Submonoid.powers x) (T := Submonoid.powers y)
    (Localization.Away x) (Localization.Away y) e h

private theorem fullFirstAwayTransport_read {R P : Type u} [CommRing R] [CommRing P]
    (e : R ≃+* P) (x : R) (y : P)
    (h : (Submonoid.powers x).map e.toMonoidHom = Submonoid.powers y) (a : R) :
    fullFirstAwayTransport e x y h (algebraMap R (Localization.Away x) a) =
      algebraMap P (Localization.Away y) (e a) :=
  IsLocalization.ringEquivOfRingEquiv_eq (M := Submonoid.powers x) (T := Submonoid.powers y)
    (S := Localization.Away x) (Q := Localization.Away y) (j := e) h a

def fullFirstUCutLocalizedEquiv : FullFirstUReciprocal K ≃+* FullFirstOldUReciprocal K :=
  fullFirstAwayTransport (actualFirstUCutEquiv K) (fullFirstURatio K) (oldUCoeff K (oldUV K))
    (fullFirstUCut_localizer_transport K)

theorem fullFirstUCutLocalizedEquiv_read (a : FirstUProductCut K) :
    fullFirstUCutLocalizedEquiv K (fullFirstURead K a) =
      algebraMap (OldUChart K) (FullFirstOldUReciprocal K) (actualFirstUCutEquiv K a) :=
  fullFirstAwayTransport_read (actualFirstUCutEquiv K) (fullFirstURatio K) (oldUCoeff K (oldUV K))
    (fullFirstUCut_localizer_transport K) a

theorem fullFirstUCutLocalizedEquiv_A :
    fullFirstUCutLocalizedEquiv K (fullFirstURawRead K (firstUProdA K)) =
      algebraMap (OldUChart K) (FullFirstOldUReciprocal K) (oldUA K) := by
  have ha : actualFirstUCutEquiv K (firstUProductCutRead K (firstUProdA K)) = oldUA K := by
    change firstUProductCutToChart K (firstUProductCutRead K (firstUProdA K)) = oldUA K
    rw [firstUProductCutToChart_read, firstURawToChart_A]
  exact (fullFirstUCutLocalizedEquiv_read K (firstUProductCutRead K (firstUProdA K))).trans
      (congrArg (algebraMap (OldUChart K) (FullFirstOldUReciprocal K)) ha)

#print axioms fullFirstUCutLocalizedEquiv
#print axioms fullFirstUCutLocalizedEquiv_read
#print axioms fullFirstUCutLocalizedEquiv_A

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
