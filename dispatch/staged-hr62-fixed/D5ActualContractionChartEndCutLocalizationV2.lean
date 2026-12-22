import D5ActualAffineEndFaceLocalizationFromBase
import D5ActualContractionCutOnAffineFrames
import D5ActualChartPrincipalCoverFiniteProjective

/-! On any real original affine chart, cutting by the inverse target
D(a) localizes its actual End of sections at a over the original target.
The ring, module and End restrictions all use the same own denominator. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {R A : CommRingCat.{u}} {T : X.Modules}

theorem nativeActualContractionEnd_localizes_on_chart_cut
    (j : Spec A ⟶ X) [IsOpenImmersion j] (π : X ⟶ Spec R)
    (b : R ⟶ A) (read : j ≫ π = Spec.map b) (e : R)
    (D : NativeOriginalAtlasOverlapData T j.opensRange j.opensRange)
    (point : NativeActualTPointwiseSplit T j.opensRange) :
    let a := nativeActualContractionGammaHom π
    let U := j.opensRange
    let V := π ⁻¹ᵁ (PrimeSpectrum.basicOpen e) ⊓ U
    letI : Module R (NativeActualEndOnOpen T U) := nativeActualEndOnOpenBaseModule a U T
    letI : Module R (NativeActualEndOnOpen T V) := nativeActualEndOnOpenBaseModule a V T
    IsLocalizedModule (Submonoid.powers e) (D.chartEndRestrictLinear a (show V ≤ U from inf_le_right)) := by
  let a := nativeActualContractionGammaHom π
  let U := j.opensRange
  let V := π ⁻¹ᵁ (PrimeSpectrum.basicOpen e) ⊓ U
  let h : V ≤ U := inf_le_right
  let C : CommRingCat.{u} := X.presheaf.obj (op U)
  let O : CommRingCat.{u} := X.presheaf.obj (op (⊤ : X.Opens))
  letI : Algebra R C := (show R →+* C from nativeActualOpenBaseScalar a U).toAlgebra
  letI : Algebra O C := (nativeActualOpenRingRestriction ⊤ U le_top).toAlgebra
  have pre : j ⁻¹ᵁ V = PrimeSpectrum.basicOpen (b.hom e) := by
    change (j ≫ π) ⁻¹ᵁ (PrimeSpectrum.basicOpen e) ⊓ j ⁻¹ᵁ j.opensRange = _
    rw [read, j.preimage_opensRange, inf_top_eq]
    exact nativeSpecBasePrincipal_preimage b e
  have eDenom : (nativeActualChartRingIso j).inv (b.hom e) = nativeActualOpenBaseScalar a U e :=
    nativeActualContractionChart_inverse_reads_scalar j π b read e
  let L := Submonoid.powers ((nativeActualChartRingIso j).inv (b.hom e))
  have targetSub : Algebra.algebraMapSubmonoid C (Submonoid.powers e) = L := by
    change (Submonoid.powers e).map (algebraMap R C).toMonoidHom = L
    rw [Submonoid.map_powers]
    exact (congrArg (fun x : C => Submonoid.powers x) eDenom).symm
  have originalSub : Algebra.algebraMapSubmonoid C (Submonoid.powers (a e)) = L := by
    change (Submonoid.powers (a e)).map (algebraMap O C).toMonoidHom = L
    rw [Submonoid.map_powers]
    exact (congrArg (fun x : C => Submonoid.powers x) eDenom).symm
  have rl : NativeActualRingLocalizes U V h L :=
    nativeActualPrincipalOpenRing_localizes j V (b.hom e) h pre
  have ml : NativeActualModuleLocalizes U V h T
      (Algebra.algebraMapSubmonoid C (Submonoid.powers (a e))) :=
    nativeActualContractionSections_localized_on_affine_cut j π b read e T point
  have ringLoc : NativeActualRingLocalizes U V h
      (Algebra.algebraMapSubmonoid C (Submonoid.powers e)) := targetSub.symm ▸ rl
  have modLoc : NativeActualModuleLocalizes U V h T
      (Algebra.algebraMapSubmonoid C (Submonoid.powers e)) :=
    (originalSub.trans targetSub.symm) ▸ ml
  have fp := nativeActualChart_finiteProjective_of_pointwiseActualFrames j T point
  exact nativeActualAffineEndFace_localizes_over_base a h D (Submonoid.powers e)
    ringLoc modLoc fp.1 fp.2

#print axioms nativeActualContractionEnd_localizes_on_chart_cut
end HigherReconstruction.D5ActualAffine
end
