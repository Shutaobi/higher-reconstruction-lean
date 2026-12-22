import D5ActualContractionGlobalEndPrincipalLocalization
import D5ActualContractionEndPushOnLocalizedOpen
import D5ActualContractionTopSectionsAffineAtlas
import D5ActualContractionOpenRingFromChart

/-! The literal manuscript push is bijective on a true target principal
open whenever its actual inverse chart is Spec(R[1/e]) over the same
original base. No property of other principal cuts is used here. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry
universe u v
variable {X : Scheme.{u}} {R : CommRingCat.{u}} {I : Type v} [Fintype I] [DecidableEq I]

theorem nativeActualContractionEndPush_bijective_of_affine_principal_cut
    (π : X ⟶ Spec R) (T : X.Modules) (e : R)
    (A : I → CommRingCat.{u}) (j : ∀ i, Spec (A i) ⟶ X) [∀ i, IsOpenImmersion (j i)]
    (coverU : (⨆ i, (j i).opensRange) = ⊤)
    (b : ∀ i, R ⟶ A i) (read : ∀ i, j i ≫ π = Spec.map (b i))
    (d : ∀ i, I → A i)
    (pair : ∀ i i', (j i) ⁻¹ᵁ (j i').opensRange = PrimeSpectrum.basicOpen (d i i'))
    (point : ∀ i, NativeActualTPointwiseSplit T (j i).opensRange)
    (k : Spec (CommRingCat.of (Localization.Away e)) ⟶ X) [IsOpenImmersion k]
    (cut : π ⁻¹ᵁ (PrimeSpectrum.basicOpen e) = k.opensRange)
    (scalar : k ≫ π = Spec.map
      (CommRingCat.ofHom (algebraMap R (Localization.Away e))))
    (fp : letI : Module R (NativeActualGlobalSections T) :=
        nativeActualGlobalSectionBaseModule (nativeActualContractionGammaHom π) T
      Module.FinitePresentation R (NativeActualGlobalSections T)) :
    let a := nativeActualContractionGammaHom π
    letI : Algebra R (End T) := nativeActualGlobalEndBaseAlgebra a T
    letI : Module R (NativeActualGlobalSections T) := nativeActualGlobalSectionBaseModule a T
    Function.Bijective (RegularPair.localized (P := End T) (T := Module.End R (NativeActualGlobalSections T))
      e (nativeActualGlobalEndPush a T).toLinearMap) := by
  let W := π ⁻¹ᵁ (PrimeSpectrum.basicOpen e)
  let q : R ⟶ CommRingCat.of (Localization.Away e) :=
    CommRingCat.ofHom (algebraMap R (Localization.Away e))
  let L := Localization.Away e
  have standardLocalization : IsLocalization (Submonoid.powers e) (Localization.Away e) :=
    inferInstance
  let std : Algebra R L := inferInstance
  have hstd : @IsLocalization R _ (Submonoid.powers e) L _ std := standardLocalization
  have awayLoc :
      letI : Algebra R (CommRingCat.of (Localization.Away e)) := q.hom.toAlgebra
      IsLocalization (Submonoid.powers e) (CommRingCat.of (Localization.Away e)) := by
    have heq : std = (show Algebra R L from q.hom.toAlgebra) :=
      Algebra.algebra_ext _ _ (fun _ => rfl)
    change @IsLocalization R _ (Submonoid.powers e) L _ q.hom.toAlgebra
    exact @Eq.ndrec (Algebra R L) std
      (fun a => @IsLocalization R _ (Submonoid.powers e) L _ a)
      hstd q.hom.toAlgebra heq
  let U (i : I) := (j i).opensRange
  exact nativeActualContractionEndPush_bijective_on_localized_open π W T (Submonoid.powers e)
    (nativeActualContractionOpen_ringLoc_of_chart_read π k W cut q scalar (Submonoid.powers e) awayLoc)
    fp
    (nativeActualContractionTopSectionRestrict_of_finiteAffineAtlas π T U A j (fun _ => rfl)
      coverU b read d pair point e)
    (nativeActualContractionEnd_eval_localizes_on_affine_principal_cut π T e A j
      coverU b read d pair point k cut)

#print axioms nativeActualContractionEndPush_bijective_of_affine_principal_cut
end HigherReconstruction.D5ActualAffine
end
