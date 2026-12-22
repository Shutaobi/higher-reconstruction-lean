import D5ActualContractionCutOnAffineFrames

/-! An actual principal overlap of two old affine charts is
localizable at the same contraction denominator. Its chart
is the original first chart cut by the given pair denominator;
the frame is that of the same T on the first chart. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {A R : CommRingCat.{u}}

theorem nativeActualContractionSections_localized_on_overlap_cut
    (j : Spec A ⟶ X) [IsOpenImmersion j] (π : X ⟶ Spec R)
    (b : R ⟶ A) (read : j ≫ π = Spec.map b) (a : R)
    (V : X.Opens) (d : A) (hV : V ≤ j.opensRange) (pre : j ⁻¹ᵁ V = PrimeSpectrum.basicOpen d)
    (T : X.Modules) (frames : NativeActualTPointwiseSplit T j.opensRange) :
    NativeActualSectionFaceLocalizesAtOriginal
      (⊤ : X.Opens) V (π ⁻¹ᵁ (PrimeSpectrum.basicOpen a) ⊓ V)
      le_top inf_le_right T (Submonoid.powers (nativeActualContractionGammaHom π a)) := by
  let q : A ⟶ CommRingCat.of (Localization.Away d) :=
    CommRingCat.ofHom (algebraMap A (Localization.Away d))
  let k := nativeSpecPrincipalImmersion A d ≫ j
  letI : IsOpenImmersion k := by
    dsimp [k]
    infer_instance
  have same : k.opensRange = V := nativeActualPrincipalImmersion_range j V d hV pre
  have readK : k ≫ π = Spec.map (b ≫ q) := by
    change (Spec.map q ≫ j) ≫ π = _
    rw [Category.assoc, read, ← Spec.map_comp]
  have framesK : NativeActualTPointwiseSplit T k.opensRange := same.symm ▸ frames.onSubopen hV
  have loc := nativeActualContractionSections_localized_on_affine_cut k π (b ≫ q) readK a T framesK
  simpa only [same] using loc

#print axioms nativeActualContractionSections_localized_on_overlap_cut
end HigherReconstruction.D5ActualAffine
end
