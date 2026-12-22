import D5ActualMeetEndModuleSheafPresentedPairLocalization
import D5ActualSchemeAffineQCFullSubcategory
import D5ActualMarkedBasisFromChartProjections

/-! Native quasi-coherence of the actual End-module sheaf of the
same pointwise finite free retract T. Every test is on the real
principal open of the supplied affine chart. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}}

theorem nativeActualMeetEndModuleSheaf_affineQC_of_pointwise
    (T : X.Modules) (point : NativeActualTPointwiseSplit T ⊤) :
    nativeActualAffineQC X (nativeActualMeetEndModuleSheaf T) := by
  intro A j hj a
  let κ : ∀ i : Unit, Spec ((fun _ : Unit => A) i) ⟶ X := fun _ => j
  letI : ∀ i, IsOpenImmersion (κ i) := fun _ => hj
  let b : Σ _ : Unit, A := ⟨(),a⟩
  let V := nativeActualChartBasicOpen j a
  let h := nativeActualChartBasicOpen_le j a
  let d := nativeActualSpecOpenPresentation_of_principal_preimage j V h a
    (nativeActualChartBasicOpen_preimage j a)
  let S := Submonoid.powers ((nativeActualChartRingIso j).inv a)
  have ringLoc : NativeActualRingLocalizes j.opensRange V h S :=
    nativeActualAtlasBasic_ringLocalizes (A := fun _ : Unit => A) κ b
  have modLoc : NativeActualModuleLocalizes j.opensRange V h T S :=
    nativeActualAtlasBasic_modLocalizes_of_pointwise (A := fun _ : Unit => A) κ
      (fun _ => point.onSubopen le_top) b
  exact nativeActualMeetEndModuleSheaf_localizes_of_presentedPair j V d h T
    (point.onSubopen le_top) S ringLoc modLoc

#print axioms nativeActualMeetEndModuleSheaf_affineQC_of_pointwise
end HigherReconstruction.D5ActualAffine
end
