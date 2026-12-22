import D5GeoKMOriginalPrincipalUnionPushout
import HROriginalKMProductPrincipalOpen

/-! The existing two named principal localization rings have their
actual product principal localization as a ring pushout. -/
noncomputable section
namespace HigherReconstruction.D5Contact.HROriginalPrincipalUnionPushout
open CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMProductPrincipalOpen
universe u
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
variable (d e : R) (p : R →+* A) (q : R →+* B)
variable (ea : Localization.Away d ≃+* A) (eb : Localization.Away e ≃+* B)

private theorem awayProductRing_isPushout :
    IsPushout (CommRingCat.ofHom (algebraMap R (Localization.Away d)))
      (CommRingCat.ofHom (algebraMap R (Localization.Away e)))
      (CommRingCat.ofHom (leftToProduct d e)) (CommRingCat.ofHom (rightToProduct d e)) :=
  principalUnion_isPushout d e (d * e) (leftToProduct d e) (rightToProduct d e)
    (RingHom.ext (leftToProduct_read d e)) (RingHom.ext (rightToProduct_read d e))
    (by intro T inst f hd he; rw [map_mul]; exact hd.mul he)

theorem namedProductRing_isPushout 
    (ha : ea.toRingHom.comp (algebraMap R (Localization.Away d)) = p)
    (hb : eb.toRingHom.comp (algebraMap R (Localization.Away e)) = q) :
    IsPushout (CommRingCat.ofHom p) (CommRingCat.ofHom q)
      (CommRingCat.ofHom (namedLeftToProduct d e ea)) (CommRingCat.ofHom (namedRightToProduct d e eb)) := by
  refine (awayProductRing_isPushout d e).of_iso (Iso.refl _) ea.toCommRingCatIso eb.toCommRingCatIso (Iso.refl _) ?_ ?_ ?_ ?_
  · rw [Iso.refl_hom, Category.id_comp]
    exact CommRingCat.hom_ext ha
  · rw [Iso.refl_hom, Category.id_comp]
    exact CommRingCat.hom_ext hb
  · rw [Iso.refl_hom, Category.comp_id]
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    change leftToProduct d e a = leftToProduct d e (ea.symm (ea a))
    rw [RingEquiv.symm_apply_apply]
  · rw [Iso.refl_hom, Category.comp_id]
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro b
    change rightToProduct d e b = rightToProduct d e (eb.symm (eb b))
    rw [RingEquiv.symm_apply_apply]

#print axioms namedProductRing_isPushout
end HigherReconstruction.D5Contact.HROriginalPrincipalUnionPushout
