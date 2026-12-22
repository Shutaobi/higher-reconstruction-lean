import Mathlib.AlgebraicGeometry.OpenImmersion

/-! A ring map already identified with a literal principal localization
gives the corresponding identified native Scheme open and its exact range.
There is no assumption about existence of arbitrary affine fiber products. -/

open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMPrincipalRingScheme

universe u
variable {R S : Type u} [CommRing R] [CommRing S]

def exactSpecMap (g : R →+* S) : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom g)

def exactPrincipalSpec (d : R) : Spec (CommRingCat.of (Localization.Away d)) ⟶ Spec (CommRingCat.of R) :=
  exactSpecMap (algebraMap R (Localization.Away d))

def exactSpecRingEquiv (e : R ≃+* S) : Spec (CommRingCat.of S) ≅ Spec (CommRingCat.of R) where
  hom := Spec.map e.toCommRingCatIso.hom
  inv := Spec.map e.toCommRingCatIso.inv
  hom_inv_id := by rw [← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]
  inv_hom_id := by rw [← Spec.map_comp, Iso.hom_inv_id, Spec.map_id]

theorem exactPrincipalSpec_open (d : R) : IsOpenImmersion (exactPrincipalSpec d) :=
  IsOpenImmersion.of_isLocalization (S := Localization.Away d) d

theorem exactPrincipalSpec_range (d : R) :
    Set.range (exactPrincipalSpec d).base = ((PrimeSpectrum.basicOpen d) : Set (PrimeSpectrum R)) :=
  PrimeSpectrum.localization_away_comap_range (Localization.Away d) d

variable (p : R →+* S) (d : R) (e : Localization.Away d ≃+* S)
variable (he : e.toRingHom.comp (algebraMap R (Localization.Away d)) = p)

include he

theorem exactSpec_principalFactor :
    exactSpecMap p = (exactSpecRingEquiv e).hom ≫ exactPrincipalSpec d := by
  rw [← he]
  simp only [exactSpecMap, exactSpecRingEquiv, exactPrincipalSpec, ← Spec.map_comp, CommRingCat.ofHom_comp]
  rfl

theorem exactSpec_principalOpen : IsOpenImmersion (exactSpecMap p) := by
  rw [exactSpec_principalFactor p d e he]
  letI := exactPrincipalSpec_open d
  infer_instance

theorem exactSpec_principalRange :
    Set.range (exactSpecMap p).base = ((PrimeSpectrum.basicOpen d) : Set (PrimeSpectrum R)) := by
  rw [exactSpec_principalFactor p d e he, ← exactPrincipalSpec_range d]
  ext x
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨(exactSpecRingEquiv e).hom.base y, by simpa only [Scheme.comp_base_apply] using hy⟩
  · rintro ⟨y, hy⟩
    have hinv : (exactSpecRingEquiv e).hom.base ((exactSpecRingEquiv e).inv.base y) = y := by
      simp only [← Scheme.comp_base_apply, Iso.inv_hom_id]
      rfl
    refine ⟨(exactSpecRingEquiv e).inv.base y, ?_⟩
    rw [Scheme.comp_base_apply, hinv]
    exact hy

#print axioms exactSpec_principalFactor
#print axioms exactSpec_principalOpen
#print axioms exactSpec_principalRange

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMPrincipalRingScheme
