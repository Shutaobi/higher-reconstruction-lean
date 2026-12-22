import Mathlib.AlgebraicGeometry.OpenImmersion

/-! Affine spectra of exact localized ratio rings with their two basic open maps.
No global ambient chart embeddings are asserted here. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.Spectra
open AlgebraicGeometry CategoryTheory
universe u

abbrev ratioSpec (S : Type u) [CommRing S] : Scheme.{u} :=
  Spec (CommRingCat.of S)

variable {A B C R : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing R]

def ratioSpecMap (f : A →+* B) : ratioSpec B ⟶ ratioSpec A :=
  Spec.map (CommRingCat.ofHom f)

theorem ratioSpecMap_comp (f : A →+* B) (g : B →+* C) :
    ratioSpecMap (g.comp f) = ratioSpecMap g ≫ ratioSpecMap f := by
  change Spec.map (CommRingCat.ofHom f ≫ CommRingCat.ofHom g) =
    Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom f)
  exact Spec.map_comp (CommRingCat.ofHom f) (CommRingCat.ofHom g)

def ratioSpecIso (e : A ≃+* B) : ratioSpec B ≅ ratioSpec A where
  hom := Spec.map (e.toCommRingCatIso).hom
  inv := Spec.map (e.toCommRingCatIso).inv
  hom_inv_id := by rw [← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]
  inv_hom_id := by rw [← Spec.map_comp, Iso.hom_inv_id, Spec.map_id]

def ratioSpecAway (a : A) : ratioSpec (Localization.Away a) ⟶ ratioSpec A :=
  ratioSpecMap (algebraMap A (Localization.Away a))

instance ratioSpecAway_isOpenImmersion (a : A) : IsOpenImmersion (ratioSpecAway a) :=
  Scheme.basic_open_isOpenImmersion (R := CommRingCat.of A) a

theorem ratioSpecAway_range (a : A) :
    (ratioSpecAway a).opensRange = PrimeSpectrum.basicOpen a := by
  apply TopologicalSpace.Opens.ext
  change Set.range (PrimeSpectrum.comap (algebraMap A (Localization.Away a))) =
    (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum A))
  exact PrimeSpectrum.localization_away_comap_range (Localization.Away a) a

def ratioPairLeft (a : A) (b : B) (e : Localization.Away a ≃+* Localization.Away b) :
    ratioSpec (Localization.Away b) ⟶ ratioSpec A :=
  (ratioSpecIso e).hom ≫ ratioSpecAway a

instance ratioPairLeft_isOpenImmersion (a : A) (b : B)
    (e : Localization.Away a ≃+* Localization.Away b) :
    IsOpenImmersion (ratioPairLeft a b e) := by
  unfold ratioPairLeft
  infer_instance

theorem ratioPairLeft_range (a : A) (b : B) (e : Localization.Away a ≃+* Localization.Away b) :
    (ratioPairLeft a b e).opensRange = PrimeSpectrum.basicOpen a := by
  change ((ratioSpecIso e).hom ≫ ratioSpecAway a).opensRange = PrimeSpectrum.basicOpen a
  exact (Scheme.Hom.opensRange_comp_of_isIso (ratioSpecIso e).hom (ratioSpecAway a)).trans
    (ratioSpecAway_range a)

theorem ratioPair_sameBase (a : A) (b : B)
    (e : Localization.Away a ≃+* Localization.Away b)
    (fa : R →+* A) (fb : R →+* B)
    (h : ∀ x : R, e (algebraMap A (Localization.Away a) (fa x)) =
      algebraMap B (Localization.Away b) (fb x)) :
    ratioPairLeft a b e ≫ ratioSpecMap fa = ratioSpecAway b ≫ ratioSpecMap fb := by
  have hC : e.toRingHom.comp ((algebraMap A (Localization.Away a)).comp fa) =
      (algebraMap B (Localization.Away b)).comp fb := by
    apply RingHom.ext
    intro x
    exact h x
  calc
    _ = ratioSpecMap (e.toRingHom.comp ((algebraMap A (Localization.Away a)).comp fa)) := by
      rw [ratioPairLeft, Category.assoc]
      change ratioSpecMap e.toRingHom ≫ ratioSpecMap (algebraMap A (Localization.Away a)) ≫
        ratioSpecMap fa = _
      rw [← ratioSpecMap_comp fa (algebraMap A (Localization.Away a)),
        ← ratioSpecMap_comp ((algebraMap A (Localization.Away a)).comp fa) e.toRingHom]
    _ = ratioSpecMap ((algebraMap B (Localization.Away b)).comp fb) :=
      congrArg (fun f : R →+* Localization.Away b => ratioSpecMap f) hC
    _ = _ := ratioSpecMap_comp fb (algebraMap B (Localization.Away b))

#print axioms ratioSpecAway_isOpenImmersion
#print axioms ratioSpecAway_range
#print axioms ratioPairLeft_isOpenImmersion
#print axioms ratioPairLeft_range
#print axioms ratioPair_sameBase

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.Spectra
end
