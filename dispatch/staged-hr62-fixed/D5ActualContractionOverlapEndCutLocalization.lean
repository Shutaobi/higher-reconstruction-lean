import D5ActualContractionChartEndCutLocalization

/-! For a genuine pair overlap chart, transport the preceding exact
End restriction through its actual original principal immersion. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {R A : CommRingCat.{u}} {T : X.Modules}

theorem nativeActualContractionEnd_localizes_on_overlap_cut
    (j : Spec A ⟶ X) [IsOpenImmersion j] (π : X ⟶ Spec R)
    (b : R ⟶ A) (read : j ≫ π = Spec.map b) (e : R)
    (U : X.Opens) (d : A) (hU : U ≤ j.opensRange) (pre : j ⁻¹ᵁ U = PrimeSpectrum.basicOpen d)
    (D : NativeOriginalAtlasOverlapData T U U) (point : NativeActualTPointwiseSplit T j.opensRange) :
    let a := nativeActualContractionGammaHom π
    let V := π ⁻¹ᵁ (PrimeSpectrum.basicOpen e) ⊓ U
    letI : Module R (NativeActualEndOnOpen T U) := nativeActualEndOnOpenBaseModule a U T
    letI : Module R (NativeActualEndOnOpen T V) := nativeActualEndOnOpenBaseModule a V T
    IsLocalizedModule (Submonoid.powers e)
      (D.chartEndRestrictLinear a (show V ≤ U from inf_le_right)) := by
  let q : A ⟶ CommRingCat.of (Localization.Away d) :=
    CommRingCat.ofHom (algebraMap A (Localization.Away d))
  let k := nativeSpecPrincipalImmersion A d ≫ j
  letI : IsOpenImmersion k := by
    dsimp [k]
    infer_instance
  have same : k.opensRange = U := nativeActualPrincipalImmersion_range j U d hU pre
  have readK : k ≫ π = Spec.map (b ≫ q) := by
    change (Spec.map q ≫ j) ≫ π = _
    rw [Category.assoc, read, ← Spec.map_comp]
  have pointK : NativeActualTPointwiseSplit T k.opensRange := same.symm ▸ point.onSubopen hU
  subst U
  exact nativeActualContractionEnd_localizes_on_chart_cut k π (b ≫ q) readK e D pointK

#print axioms nativeActualContractionEnd_localizes_on_overlap_cut
end HigherReconstruction.D5ActualAffine
end
