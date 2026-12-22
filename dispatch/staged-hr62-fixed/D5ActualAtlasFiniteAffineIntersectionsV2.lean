import D5ActualAtlasFinitePrincipalIntersections
import Mathlib.AlgebraicGeometry.OpenImmersion

/-! Affine realization of a genuine finite intersection in the original
scheme. The output is an isomorphism to its canonical open restriction
over that scheme, not an abstract affine model with no comparison map. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped BigOperators
universe u v

def nativeSpecPrincipalImmersion (A : CommRingCat.{u}) (a : A) :
    Spec (CommRingCat.of (Localization.Away a)) ⟶ Spec A :=
  Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away a)))

instance (A : CommRingCat.{u}) (a : A) :
    IsOpenImmersion (nativeSpecPrincipalImmersion A a) :=
  Scheme.basic_open_isOpenImmersion (R:=A) a

theorem nativeSpecPrincipalImmersion_range (A : CommRingCat.{u}) (a : A) :
    (nativeSpecPrincipalImmersion A a).opensRange = PrimeSpectrum.basicOpen a := by
  apply Opens.ext
  change Set.range (PrimeSpectrum.comap (algebraMap A (Localization.Away a))) =
    (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum A))
  exact PrimeSpectrum.localization_away_comap_range (Localization.Away a) a

theorem nativeActualPrincipalImmersion_range {X : Scheme.{u}} {A : CommRingCat.{u}}
    (j : Spec A ⟶ X) [IsOpenImmersion j] (W : X.Opens) (a : A)
    (hsub : W ≤ j.opensRange) (hread : j ⁻¹ᵁ W = PrimeSpectrum.basicOpen a) :
    (nativeSpecPrincipalImmersion A a ≫ j).opensRange = W := by
  rw [Scheme.Hom.opensRange_comp, nativeSpecPrincipalImmersion_range, ← hread,
    j.image_preimage_eq_opensRange_inter, inf_eq_right.mpr hsub]

private theorem nativeActualPrincipalImmersion_range_to_restrict
    {X : Scheme.{u}} {A : CommRingCat.{u}}
    (j : Spec A ⟶ X) [IsOpenImmersion j] (W : X.Opens) (a : A)
    (hsub : W ≤ j.opensRange) (hread : j ⁻¹ᵁ W = PrimeSpectrum.basicOpen a) :
    Set.range (nativeSpecPrincipalImmersion A a ≫ j).base =
      Set.range (X.ofRestrict (Opens.isOpenEmbedding W)).base := by
  calc
    _ = (W : Set X) := congrArg (fun V : X.Opens => (V : Set X))
      (nativeActualPrincipalImmersion_range j W a hsub hread)
    _ = _ := Subtype.range_coe_subtype.symm

def nativeActualPrincipalOpenIso {X : Scheme.{u}} {A : CommRingCat.{u}}
    (j : Spec A ⟶ X) [IsOpenImmersion j] (W : X.Opens) (a : A)
    (hsub : W ≤ j.opensRange) (hread : j ⁻¹ᵁ W = PrimeSpectrum.basicOpen a) :
    Spec (CommRingCat.of (Localization.Away a)) ≅ X.restrict (Opens.isOpenEmbedding W) :=
  IsOpenImmersion.isoOfRangeEq (nativeSpecPrincipalImmersion A a ≫ j)
    (X.ofRestrict (Opens.isOpenEmbedding W))
    (nativeActualPrincipalImmersion_range_to_restrict j W a hsub hread)

theorem nativeActualPrincipalOpenIso_overOriginal {X : Scheme.{u}} {A : CommRingCat.{u}}
    (j : Spec A ⟶ X) [IsOpenImmersion j] (W : X.Opens) (a : A)
    (hsub : W ≤ j.opensRange) (hread : j ⁻¹ᵁ W = PrimeSpectrum.basicOpen a) :
    (nativeActualPrincipalOpenIso j W a hsub hread).hom ≫ X.ofRestrict (Opens.isOpenEmbedding W) =
      nativeSpecPrincipalImmersion A a ≫ j :=
  IsOpenImmersion.isoOfRangeEq_hom_fac (nativeSpecPrincipalImmersion A a ≫ j)
    (X.ofRestrict (Opens.isOpenEmbedding W))
    (nativeActualPrincipalImmersion_range_to_restrict j W a hsub hread)

def nativeActualFiniteIntersectionIso {X : Scheme.{u}} {I : Type v} {A : CommRingCat.{u}}
    (U : I → X.Opens) (s : Finset I) {anchor : I} (ha : anchor ∈ s)
    (j : Spec A ⟶ X) [IsOpenImmersion j] (sameChart : U anchor = j.opensRange)
    (d : I → A) (principal : ∀ i ∈ s, j ⁻¹ᵁ (U i) = PrimeSpectrum.basicOpen (d i)) :
    Spec (CommRingCat.of (Localization.Away (∏ i ∈ s, d i))) ≅
      X.restrict (Opens.isOpenEmbedding (nativeAtlasFiniteIntersection U s)) :=
  nativeActualPrincipalOpenIso j (nativeAtlasFiniteIntersection U s) (∏ i ∈ s, d i)
    ((nativeAtlasFiniteIntersection_le U ha).trans (le_of_eq sameChart))
    (nativeAtlasFiniteIntersection_preimage_eq_principal j U s d principal)

theorem nativeActualFiniteIntersectionIso_overOriginal
    {X : Scheme.{u}} {I : Type v} {A : CommRingCat.{u}}
    (U : I → X.Opens) (s : Finset I) {anchor : I} (ha : anchor ∈ s)
    (j : Spec A ⟶ X) [IsOpenImmersion j] (sameChart : U anchor = j.opensRange)
    (d : I → A) (principal : ∀ i ∈ s, j ⁻¹ᵁ (U i) = PrimeSpectrum.basicOpen (d i)) :
    (nativeActualFiniteIntersectionIso U s ha j sameChart d principal).hom ≫
      X.ofRestrict (Opens.isOpenEmbedding (nativeAtlasFiniteIntersection U s)) =
      nativeSpecPrincipalImmersion A (∏ i ∈ s, d i) ≫ j :=
  nativeActualPrincipalOpenIso_overOriginal j (nativeAtlasFiniteIntersection U s) (∏ i ∈ s, d i)
    ((nativeAtlasFiniteIntersection_le U ha).trans (le_of_eq sameChart))
    (nativeAtlasFiniteIntersection_preimage_eq_principal j U s d principal)

#print axioms nativeSpecPrincipalImmersion_range
#print axioms nativeActualPrincipalImmersion_range
#print axioms nativeActualPrincipalOpenIso_overOriginal
#print axioms nativeActualFiniteIntersectionIso
#print axioms nativeActualFiniteIntersectionIso_overOriginal
end HigherReconstruction.D5ActualAffine
end
