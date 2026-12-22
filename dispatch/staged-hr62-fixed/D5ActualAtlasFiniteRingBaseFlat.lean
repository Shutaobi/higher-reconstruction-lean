import D5ActualChartStructureBaseRead
import D5ActualAtlasFiniteIntersectionRingLocalization
import D5ActualLocalizationFlatBasic

/-! Flatness on original coordinate charts transfers to the actual
principal overlaps over the same base of X. No claim is made that
the tautological module or a positive Čech complex is exact here. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open scoped BigOperators
universe u v
variable {X : Scheme.{u}} {A B : CommRingCat.{u}}

theorem nativeActualChartStructureRing_flat
    (p : X ⟶ Spec B) (j : Spec A ⟶ X) [IsOpenImmersion j]
    (α : B ⟶ A) (sq : j ≫ p = Spec.map α)
    (hflat : letI : Module B A := Module.compHom A α.hom; Module.Flat B A) :
    let R := X.presheaf.obj (op j.opensRange)
    letI : Module B R := Module.compHom R (nativeActualOpenBaseScalar (nativeActualStructureBaseHom p) j.opensRange)
    Module.Flat B R := by
  let R : CommRingCat.{u} := X.presheaf.obj (op j.opensRange)
  let f := nativeActualOpenBaseScalar (nativeActualStructureBaseHom p) j.opensRange
  letI : Algebra B R := f.toAlgebra
  letI : Algebra B A := α.hom.toAlgebra
  letI : Module.Flat B A := hflat
  let e : R ≃ₐ[B] A :=
    { (nativeActualChartRingIso j).commRingCatIsoToRingEquiv with
      commutes' := fun b => DFunLike.congr_fun (nativeActualChartStructureBase_read p j α sq) b }
  exact Module.Flat.of_linearEquiv e.symm.toLinearEquiv

theorem nativeActualPrincipalStructureRing_flat
    (p : X ⟶ Spec B) (j : Spec A ⟶ X) [IsOpenImmersion j]
    (W : X.Opens) (a : A) (hW : W ≤ j.opensRange) (readW : j ⁻¹ᵁ W = PrimeSpectrum.basicOpen a)
    (baseFlat :
      let R := X.presheaf.obj (op j.opensRange)
      letI : Module B R := Module.compHom R (nativeActualOpenBaseScalar (nativeActualStructureBaseHom p) j.opensRange)
      Module.Flat B R) :
    let D := X.presheaf.obj (op W)
    letI : Module B D := Module.compHom D (nativeActualOpenBaseScalar (nativeActualStructureBaseHom p) W)
    Module.Flat B D := by
  let R : CommRingCat.{u} := X.presheaf.obj (op j.opensRange)
  let D : CommRingCat.{u} := X.presheaf.obj (op W)
  let f := nativeActualStructureBaseHom p
  letI : Algebra B R := (nativeActualOpenBaseScalar f j.opensRange).toAlgebra
  letI : Algebra B D := (nativeActualOpenBaseScalar f W).toAlgebra
  letI : Algebra R D := (X.presheaf.map (homOfLE hW).op).hom.toAlgebra
  letI : IsScalarTower B R D := IsScalarTower.of_algebraMap_eq
    (fun b => (nativeActualOpenBaseScalar_face f j.opensRange W hW b).symm)
  let S := Submonoid.powers ((nativeActualChartRingIso j).inv a)
  letI : IsLocalization S D := nativeActualPrincipalOpenRing_localizes j W a hW readW
  letI : Module.Flat B R := baseFlat
  letI : Module.Flat R D := actualLocalizationRing_flat R D S
  exact actualFlat_through_algebra B R D

theorem nativeActualFiniteIntersectionStructureRing_flat
    {I : Type v} (p : X ⟶ Spec B) (U : I → X.Opens) (s : Finset I) {k : I} (hk : k ∈ s)
    (j : Spec A ⟶ X) [IsOpenImmersion j] (sameChart : U k = j.opensRange)
    (d : I → A) (principal : ∀ i ∈ s, j ⁻¹ᵁ (U i) = PrimeSpectrum.basicOpen (d i))
    (α : B ⟶ A) (sq : j ≫ p = Spec.map α)
    (hflat : letI : Module B A := Module.compHom A α.hom; Module.Flat B A) :
    let W := nativeAtlasFiniteIntersection U s
    let D := X.presheaf.obj (op W)
    letI : Module B D := Module.compHom D (nativeActualOpenBaseScalar (nativeActualStructureBaseHom p) W)
    Module.Flat B D :=
  nativeActualPrincipalStructureRing_flat p j (nativeAtlasFiniteIntersection U s) (∏ i ∈ s, d i)
    ((nativeAtlasFiniteIntersection_le U hk).trans (le_of_eq sameChart))
    (nativeActualFiniteIntersection_preimage_eq_principal j U s d principal)
    (nativeActualChartStructureRing_flat p j α sq hflat)

#print axioms nativeActualChartStructureRing_flat
#print axioms nativeActualPrincipalStructureRing_flat
#print axioms nativeActualFiniteIntersectionStructureRing_flat
end HigherReconstruction.D5ActualAffine
end
