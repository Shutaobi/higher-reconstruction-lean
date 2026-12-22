import D5ActualAtlasFiniteIntersectionRingFace
import D5NativeKMPrincipalScalarsLocalization
import Mathlib.RingTheory.Localization.Basic

/-! The oriented square from the true chart identifies the actual
ring restriction as localization. A second principal cut is also a
localization of the genuine intermediate section ring. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u

theorem nativeActualPrincipalOpenRing_localizes {X : Scheme.{u}} {A : CommRingCat.{u}}
    (j : Spec A ⟶ X) [IsOpenImmersion j] (W : X.Opens) (a : A)
    (hsub : W ≤ j.opensRange) (hread : j ⁻¹ᵁ W = PrimeSpectrum.basicOpen a) :
    letI : Algebra (X.presheaf.obj (op j.opensRange)) (X.presheaf.obj (op W)) :=
      (X.presheaf.map (homOfLE hsub).op).hom.toAlgebra
    IsLocalization.Away ((nativeActualChartRingIso j).inv a) (X.presheaf.obj (op W)) := by
  let R : CommRingCat.{u} := X.presheaf.obj (op j.opensRange)
  let D : CommRingCat.{u} := X.presheaf.obj (op W)
  let L : CommRingCat.{u} := CommRingCat.of (Localization.Away a)
  let eA : A ≃+* R := (nativeActualChartRingIso j).symm.commRingCatIsoToRingEquiv
  let eD : D ≃+* L := (nativeActualPrincipalOpenRingIso j W a hsub hread).commRingCatIsoToRingEquiv
  letI : Algebra R L := ((algebraMap A L).comp eA.symm.toRingHom).toAlgebra
  haveI : IsLocalization.Away (eA a) L := by
    have h := IsLocalization.isLocalization_of_base_ringEquiv (Submonoid.powers a) L eA
    simpa only [Submonoid.map_powers, IsLocalization.Away] using h
  letI : Algebra R D := (X.presheaf.map (homOfLE hsub).op).hom.toAlgebra
  let e : D ≃ₐ[R] L :=
    { eD with
      commutes' := fun x =>
        congrArg (fun f : R ⟶ L => f x)
          (nativeActualPrincipalOpenRingIso_originalRestriction j W a hsub hread) }
  change IsLocalization.Away (eA a) D
  exact IsLocalization.isLocalization_of_algEquiv (Submonoid.powers (eA a)) e.symm

theorem nativeActualNestedPrincipalOpenRing_localizes {X : Scheme.{u}} {A : CommRingCat.{u}}
    (j : Spec A ⟶ X) [IsOpenImmersion j] (W Z : X.Opens) (a b : A)
    (hW : W ≤ j.opensRange) (hZ : Z ≤ W)
    (readW : j ⁻¹ᵁ W = PrimeSpectrum.basicOpen a) (readZ : j ⁻¹ᵁ Z = PrimeSpectrum.basicOpen b) :
    letI : Algebra (X.presheaf.obj (op W)) (X.presheaf.obj (op Z)) :=
      (X.presheaf.map (homOfLE hZ).op).hom.toAlgebra
    IsLocalization.Away ((nativeActualPrincipalOpenRingIso j W a hW readW).inv
      (algebraMap A (Localization.Away a) b)) (X.presheaf.obj (op Z)) := by
  let k := nativeSpecPrincipalImmersion A a ≫ j
  letI : IsOpenImmersion k := by
    dsimp [k]
    infer_instance
  have same : k.opensRange = W := nativeActualPrincipalImmersion_range j W a hW readW
  have read : k ⁻¹ᵁ Z = PrimeSpectrum.basicOpen (algebraMap A (Localization.Away a) b) := by
    change nativeSpecPrincipalImmersion A a ⁻¹ᵁ (j ⁻¹ᵁ Z) = _
    rw [readZ]
    exact nativeSpecBasePrincipal_preimage
      (CommRingCat.ofHom (algebraMap A (Localization.Away a))) b
  subst W
  exact nativeActualPrincipalOpenRing_localizes k Z (algebraMap A (Localization.Away a) b) hZ read

#print axioms nativeActualPrincipalOpenRing_localizes
#print axioms nativeActualNestedPrincipalOpenRing_localizes
end HigherReconstruction.D5ActualAffine
end
