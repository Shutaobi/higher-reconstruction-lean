import D5GeoKMNamedPrincipalLocalizationPushout

/-! Convert a ring homomorphism cycle to the corresponding category
cycle before choosing any concrete ring or localization. -/
namespace HigherReconstruction.D5Contact.HROriginalRingHomCycle
open CategoryTheory
universe u
variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]

theorem ringHomCycle_toCat (f : A →+* B) (g : B →+* C) (h : C →+* A)
    (w : h.comp (g.comp f) = RingHom.id A) :
    CommRingCat.ofHom f ≫ CommRingCat.ofHom g ≫ CommRingCat.ofHom h = 𝟙 (CommRingCat.of A) := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  exact DFunLike.congr_fun w a

#print axioms ringHomCycle_toCat
end HigherReconstruction.D5Contact.HROriginalRingHomCycle
