import HROriginalKMOriginalFirstWireOffSidePushout
import D5GeoKMOriginalFirstVWirePresentationEquiv
import HROriginalKMPrincipalRingScheme
import HROriginalKMNativeSpecPushout

/-! Pull back the actual original V chart along D(B) and D(C) in the
original affine wire hypersurface. Both pullbacks are the original
base open itself, with the identity first projection. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVOffPrincipal

open WireSideBaseChange HROriginalFirstWireOffSidePushout
open HROriginalFirstVWireSide HROriginalWireBase
open HROriginalKMPrincipalRingScheme HROriginalKMNativeSpecPushout
universe u
variable (K : Type u) [Field K]

theorem originalFirstWire_relation :
    (originalVWireSide K).a * (originalVWireSide K).c + (originalVWireSide K).b * (originalVWireSide K).e = 0 := by
  change (Ideal.Quotient.mk (EquationIdeal K)) (rawA K) * (Ideal.Quotient.mk (EquationIdeal K)) (rawC K) +
      (Ideal.Quotient.mk (EquationIdeal K)) (rawB K) * (Ideal.Quotient.mk (EquationIdeal K)) (rawD K) = 0
  rw [← map_mul, ← map_mul, ← map_add]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

private theorem pullSideBase_away_replace_chart {R E X S : Type u}
    [CommRing R] [CommRing E] [CommRing X] [CommRing S]
    (p : R →+* E) (f : R →+* S) (r : R →+* X) (s : X →+* S) (e : E ≃+* X)
    (h : IsPushout (CommRingCat.ofHom r) (CommRingCat.ofHom f) (CommRingCat.ofHom s) (𝟙 _))
    (hr : e.toRingHom.comp p = r) :
    IsPushout (CommRingCat.ofHom p) (CommRingCat.ofHom f) (CommRingCat.ofHom (s.comp e.toRingHom)) (𝟙 _) := by
  refine h.of_iso (Iso.refl _) e.symm.toCommRingCatIso (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · rw [Iso.refl_hom, Category.id_comp]
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change e.symm (r x) = p x
    have hx : e (p x) = r x := DFunLike.congr_fun hr x
    rw [← hx, RingEquiv.symm_apply_apply]
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · rw [Iso.refl_hom, Category.comp_id]
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change s x = s (e (e.symm x))
    rw [RingEquiv.apply_symm_apply]
  · exact (Category.comp_id _).trans (Category.id_comp _).symm

def originalVOpenBRead : FirstVProductCut K →+* Localization.Away (originalVWireSide K).b :=
  (sideIntoAwayB (originalVWireSide K) (originalFirstWire_relation K)).comp
    (originalVWirePresentation K).toRingHom

def originalVOpenCRead : FirstVProductCut K →+* Localization.Away (originalVWireSide K).c :=
  (sideIntoAwayC (originalVWireSide K) (originalFirstWire_relation K)).comp
    (originalVWirePresentation K).toRingHom

theorem originalVOpenB_isPullback :
    IsPullback (exactSpecMap (originalVOpenBRead K)) (𝟙 _) (vProjection K)
      (exactPrincipalSpec (originalVWireSide K).b) := by
  have h := pullSideBase_away_replace_chart (vRead K) (algebraMap (HROriginalWireBase.Surface K) (Localization.Away (originalVWireSide K).b))
    (sideBase (originalVWireSide K)) (sideIntoAwayB (originalVWireSide K) (originalFirstWire_relation K))
    (originalVWirePresentation K) (sideIntoAwayB_isPushout (originalVWireSide K) (originalFirstWire_relation K))
    (originalVWirePresentation_wire K)
  simpa only [Spec.map_id] using (nativeSpec_of_ring_pushout h).flip

theorem originalVOpenC_isPullback :
    IsPullback (exactSpecMap (originalVOpenCRead K)) (𝟙 _) (vProjection K)
      (exactPrincipalSpec (originalVWireSide K).c) := by
  have h := pullSideBase_away_replace_chart (vRead K) (algebraMap (HROriginalWireBase.Surface K) (Localization.Away (originalVWireSide K).c))
    (sideBase (originalVWireSide K)) (sideIntoAwayC (originalVWireSide K) (originalFirstWire_relation K))
    (originalVWirePresentation K) (sideIntoAwayC_isPushout (originalVWireSide K) (originalFirstWire_relation K))
    (originalVWirePresentation_wire K)
  simpa only [Spec.map_id] using (nativeSpec_of_ring_pushout h).flip

#print axioms originalFirstWire_relation
#print axioms originalVOpenB_isPullback
#print axioms originalVOpenC_isPullback

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVOffPrincipal
