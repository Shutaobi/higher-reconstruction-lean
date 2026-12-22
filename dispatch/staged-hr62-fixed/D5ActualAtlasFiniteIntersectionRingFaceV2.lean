import D5ActualAtlasFiniteAffineIntersections

/-! On an actual finite intersection the identification of its
structure sections with the localized chart ring respects the actual
source chart restriction and hence the same old base scalar map. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open scoped BigOperators
universe u v

private theorem nativeActualOpenTopBound {X Y : Scheme.{u}}
    (j : Y ⟶ X) [IsOpenImmersion j] (W : X.Opens) (isImage : j.opensRange = W) :
    (⊤ : Y.Opens) ≤ j ⁻¹ᵁ W := by
  rw [← isImage, j.preimage_opensRange]

def nativeActualOpenTopRingIso {X Y : Scheme.{u}}
    (j : Y ⟶ X) [IsOpenImmersion j] (W : X.Opens) (isImage : j.opensRange = W) :
    X.presheaf.obj (op W) ≅ Y.presheaf.obj (op ⊤) :=
  X.presheaf.mapIso (eqToIso (j.image_top_eq_opensRange.trans isImage)).op ≪≫ j.appIso ⊤

theorem nativeActualOpenTopRingIso_hom {X Y : Scheme.{u}}
    (j : Y ⟶ X) [IsOpenImmersion j] (W : X.Opens) (isImage : j.opensRange = W) :
    (nativeActualOpenTopRingIso j W isImage).hom = j.appLE W ⊤ (nativeActualOpenTopBound j W isImage) := by
  let e : (j ''ᵁ (⊤ : Y.Opens)) = W := j.image_top_eq_opensRange.trans isImage
  change X.presheaf.map (eqToIso e).op.hom ≫ (j.appIso (⊤ : Y.Opens)).hom = _
  have cmp : (eqToIso e).op.hom = (homOfLE e.le).op := Subsingleton.elim _ _
  rw [cmp, Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE]

theorem nativeActualOpenTopRingIso_restrict {X Y Z : Scheme.{u}}
    (j : Y ⟶ X) [IsOpenImmersion j] (r : Z ⟶ Y) [IsOpenImmersion r] (W : X.Opens)
    (isImage : (r ≫ j).opensRange = W) (h : W ≤ j.opensRange) :
    X.presheaf.map (homOfLE h).op ≫ (nativeActualOpenTopRingIso (r ≫ j) W isImage).hom =
      (nativeActualOpenTopRingIso j j.opensRange rfl).hom ≫ r.appTop := by
  rw [nativeActualOpenTopRingIso_hom, nativeActualOpenTopRingIso_hom, Scheme.Hom.map_appLE]
  have hr : r.appTop = r.appLE (⊤ : Y.Opens) (⊤ : Z.Opens)
      (show (⊤ : Z.Opens) ≤ r ⁻¹ᵁ (⊤ : Y.Opens) from le_rfl) :=
    r.app_eq_appLE (U := (⊤ : Y.Opens))
  rw [hr, Scheme.appLE_comp_appLE]

def nativeActualChartRingIso {X : Scheme.{u}} {A : CommRingCat.{u}} (j : Spec A ⟶ X)
    [IsOpenImmersion j] : X.presheaf.obj (op j.opensRange) ≅ A :=
  nativeActualOpenTopRingIso j j.opensRange rfl ≪≫ Scheme.ΓSpecIso A

def nativeActualPrincipalOpenRingIso {X : Scheme.{u}} {A : CommRingCat.{u}}
    (j : Spec A ⟶ X) [IsOpenImmersion j] (W : X.Opens) (a : A)
    (hsub : W ≤ j.opensRange) (hread : j ⁻¹ᵁ W = PrimeSpectrum.basicOpen a) :
    X.presheaf.obj (op W) ≅ CommRingCat.of (Localization.Away a) :=
  nativeActualOpenTopRingIso (nativeSpecPrincipalImmersion A a ≫ j) W
    (nativeActualPrincipalImmersion_range j W a hsub hread) ≪≫
      Scheme.ΓSpecIso (CommRingCat.of (Localization.Away a))

theorem nativeActualPrincipalOpenRingIso_originalRestriction
    {X : Scheme.{u}} {A : CommRingCat.{u}}
    (j : Spec A ⟶ X) [IsOpenImmersion j] (W : X.Opens) (a : A)
    (hsub : W ≤ j.opensRange) (hread : j ⁻¹ᵁ W = PrimeSpectrum.basicOpen a) :
    X.presheaf.map (homOfLE hsub).op ≫ (nativeActualPrincipalOpenRingIso j W a hsub hread).hom =
      (nativeActualChartRingIso j).hom ≫ CommRingCat.ofHom (algebraMap A (Localization.Away a)) := by
  rw [nativeActualPrincipalOpenRingIso, nativeActualChartRingIso,
    Iso.trans_hom, Iso.trans_hom, ← Category.assoc, nativeActualOpenTopRingIso_restrict,
    Category.assoc, nativeSpecPrincipalImmersion, Scheme.ΓSpecIso_naturality, ← Category.assoc]

def nativeActualFiniteIntersectionRingIso
    {X : Scheme.{u}} {I : Type v} {A : CommRingCat.{u}}
    (U : I → X.Opens) (s : Finset I) {anchor : I} (ha : anchor ∈ s)
    (j : Spec A ⟶ X) [IsOpenImmersion j] (sameChart : U anchor = j.opensRange)
    (d : I → A) (principal : ∀ i ∈ s, j ⁻¹ᵁ (U i) = PrimeSpectrum.basicOpen (d i)) :
    X.presheaf.obj (op (nativeAtlasFiniteIntersection U s)) ≅
      CommRingCat.of (Localization.Away (∏ i ∈ s, d i)) :=
  nativeActualPrincipalOpenRingIso j (nativeAtlasFiniteIntersection U s) (∏ i ∈ s, d i)
    ((nativeAtlasFiniteIntersection_le U ha).trans (le_of_eq sameChart))
    (nativeAtlasFiniteIntersection_preimage_eq_principal j U s d principal)

#print axioms nativeActualOpenTopRingIso_hom
#print axioms nativeActualOpenTopRingIso_restrict
#print axioms nativeActualPrincipalOpenRingIso_originalRestriction
#print axioms nativeActualFiniteIntersectionRingIso
end HigherReconstruction.D5ActualAffine
end
