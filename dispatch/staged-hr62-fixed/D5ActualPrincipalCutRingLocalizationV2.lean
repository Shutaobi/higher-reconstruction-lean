import D5ActualPrincipalCutDenominator
import D5ActualAtlasFiniteIntersectionRingLocalization

/-! Cut an actual principal subchart by another principal of the
same original chart. The denominator in the subchart's true O-ring
is exactly the image of the original denominator submonoid. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {A : CommRingCat.{u}}

theorem nativeActualPrincipalCut_ring_localizesAtOriginal
    (j : Spec A ⟶ X) [IsOpenImmersion j] (V W : X.Opens) (a b : A)
    (hV : V ≤ j.opensRange) (preV : j ⁻¹ᵁ V = PrimeSpectrum.basicOpen a)
    (preW : j ⁻¹ᵁ W = PrimeSpectrum.basicOpen b) :
    letI : Algebra (X.presheaf.obj (op j.opensRange)) (X.presheaf.obj (op V)) :=
      (nativeActualOpenRingRestriction j.opensRange V hV).toAlgebra
    letI : Algebra (X.presheaf.obj (op V)) (X.presheaf.obj (op (W ⊓ V))) :=
      (nativeActualOpenRingRestriction V (W ⊓ V) inf_le_right).toAlgebra
    IsLocalization (Algebra.algebraMapSubmonoid (X.presheaf.obj (op V))
      (Submonoid.powers ((nativeActualChartRingIso j).inv b)))
      (X.presheaf.obj (op (W ⊓ V))) := by
  let R : CommRingCat.{u} := X.presheaf.obj (op j.opensRange)
  let D : CommRingCat.{u} := X.presheaf.obj (op V)
  let E : CommRingCat.{u} := X.presheaf.obj (op (W ⊓ V))
  letI : Algebra R D := (nativeActualOpenRingRestriction j.opensRange V hV).toAlgebra
  letI : Algebra D E := (nativeActualOpenRingRestriction V (W ⊓ V) inf_le_right).toAlgebra
  change IsLocalization ((Submonoid.powers ((nativeActualChartRingIso j).inv b)).map
    (algebraMap R D).toMonoidHom) E
  rw [Submonoid.map_powers]
  have changeDenom : algebraMap R D ((nativeActualChartRingIso j).inv b) =
      (nativeActualPrincipalOpenRingIso j V a hV preV).inv (algebraMap A (Localization.Away a) b) :=
    nativeActualPrincipalCutDenominator_reads j V a b hV preV
  change IsLocalization (Submonoid.powers (algebraMap R D ((nativeActualChartRingIso j).inv b))) E
  have denomPowers :
      Submonoid.powers (algebraMap R D ((nativeActualChartRingIso j).inv b)) =
        Submonoid.powers ((nativeActualPrincipalOpenRingIso j V a hV preV).inv
          (algebraMap A (Localization.Away a) b)) :=
    congrArg Submonoid.powers changeDenom
  rw [denomPowers]
  let k := nativeSpecPrincipalImmersion A a ≫ j
  letI : IsOpenImmersion k := by
    dsimp [k]
    infer_instance
  have same : k.opensRange = V := nativeActualPrincipalImmersion_range j V a hV preV
  have preCutW : k ⁻¹ᵁ W =
      PrimeSpectrum.basicOpen (algebraMap A (Localization.Away a) b) := by
    change nativeSpecPrincipalImmersion A a ⁻¹ᵁ (j ⁻¹ᵁ W) = _
    rw [preW]
    exact nativeSpecBasePrincipal_preimage
      (CommRingCat.ofHom (algebraMap A (Localization.Away a))) b
  have preCut : k ⁻¹ᵁ (W ⊓ V) =
      PrimeSpectrum.basicOpen (algebraMap A (Localization.Away a) b) := by
    change k ⁻¹ᵁ W ⊓ k ⁻¹ᵁ V = _
    rw [preCutW, ← same, k.preimage_opensRange, inf_top_eq]
  subst V
  change IsLocalization.Away ((nativeActualChartRingIso k).inv (algebraMap A (Localization.Away a) b))
    (X.presheaf.obj (op (W ⊓ k.opensRange)))
  exact nativeActualPrincipalOpenRing_localizes k (W ⊓ k.opensRange)
    (algebraMap A (Localization.Away a) b) inf_le_right preCut

#print axioms nativeActualPrincipalCut_ring_localizesAtOriginal
end HigherReconstruction.D5ActualAffine
end
