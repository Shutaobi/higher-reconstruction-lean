import HROriginalKMOriginalFirstVOffPrincipal
import D5GeoKMOriginalFirstUWirePresentationEquiv

/-! The exact reversed wire relations are the same two equations;
the U presentation over D(A),D(D) uses them without inverting V. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstUOffPrincipal
open WireSideBaseChange HROriginalFirstWireOffSidePushout
open HROriginalFirstUWireSide HROriginalFirstVWireSide HROriginalWireBase HROriginalFirstVOffPrincipal
open HROriginalKMPrincipalRingScheme HROriginalKMNativeSpecPushout
universe u
variable (K : Type u) [Field K]

theorem originalFirstUWire_relation :
    (originalUWireSide K).a * (originalUWireSide K).c + (originalUWireSide K).b * (originalUWireSide K).e = 0 := by
  change (originalVWireSide K).b * (originalVWireSide K).e +
      (originalVWireSide K).a * (originalVWireSide K).c = 0
  rw [add_comm, originalFirstWire_relation]

private theorem nativeU_cocone (S : Type u) [CommRing S]
    (f : HROriginalWireBase.Surface K →+* S) (s : Chart (originalUWireSide K) →+* S)
    (h : IsPushout (CommRingCat.ofHom (sideBase (originalUWireSide K))) (CommRingCat.ofHom f)
      (CommRingCat.ofHom s) (𝟙 _)) :
    IsPushout (CommRingCat.ofHom (uRead K)) (CommRingCat.ofHom f)
      (CommRingCat.ofHom (s.comp (originalUWirePresentation K).toRingHom)) (𝟙 _) := by
  let e := originalUWirePresentation K
  refine h.of_iso (Iso.refl _) e.symm.toCommRingCatIso (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · rw [Iso.refl_hom, Category.id_comp]
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change e.symm (sideBase (originalUWireSide K) x) = uRead K x
    have h := DFunLike.congr_fun (originalUWirePresentation_wire K) x
    change e (uRead K x) = sideBase (originalUWireSide K) x at h
    rw [← h, RingEquiv.symm_apply_apply]
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · rw [Iso.refl_hom, Category.comp_id]
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change s x = s (e (e.symm x))
    rw [RingEquiv.apply_symm_apply]
  · exact (Category.comp_id _).trans (Category.id_comp _).symm

abbrev originalUOpenARead : FirstUProductCut K →+* Localization.Away (originalVWireSide K).a :=
  (sideIntoAwayB (originalUWireSide K) (originalFirstUWire_relation K)).comp
    (originalUWirePresentation K).toRingHom

abbrev originalUOpenDRead : FirstUProductCut K →+* Localization.Away (originalVWireSide K).e :=
  (sideIntoAwayC (originalUWireSide K) (originalFirstUWire_relation K)).comp
    (originalUWirePresentation K).toRingHom

theorem originalUOpenA_isPullback :
    IsPullback (exactSpecMap (originalUOpenARead K)) (𝟙 _) (uProjection K)
      (exactPrincipalSpec (originalVWireSide K).a) := by
  have h := nativeU_cocone K _ (algebraMap (HROriginalWireBase.Surface K) (Localization.Away (originalUWireSide K).b))
    (sideIntoAwayB (originalUWireSide K) (originalFirstUWire_relation K))
    (sideIntoAwayB_isPushout (originalUWireSide K) (originalFirstUWire_relation K))
  simpa only [Spec.map_id] using (nativeSpec_of_ring_pushout h).flip

theorem originalUOpenD_isPullback :
    IsPullback (exactSpecMap (originalUOpenDRead K)) (𝟙 _) (uProjection K)
      (exactPrincipalSpec (originalVWireSide K).e) := by
  have h := nativeU_cocone K _ (algebraMap (HROriginalWireBase.Surface K) (Localization.Away (originalUWireSide K).c))
    (sideIntoAwayC (originalUWireSide K) (originalFirstUWire_relation K))
    (sideIntoAwayC_isPushout (originalUWireSide K) (originalFirstUWire_relation K))
  simpa only [Spec.map_id] using (nativeSpec_of_ring_pushout h).flip

#print axioms originalFirstUWire_relation
#print axioms originalUOpenA_isPullback
#print axioms originalUOpenD_isPullback
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstUOffPrincipal
