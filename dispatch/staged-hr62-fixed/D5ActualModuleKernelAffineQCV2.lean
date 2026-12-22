import D5ActualModuleKernelSectionLocalizationV3
import D5ActualSchemeAffineQCFullSubcategory
import D5ActualMarkedBasisFromChartProjections

/-! Native affine-principal QC for the actual categorical kernel of
two same-X QC modules. No epimorphism or global section exactness
is used. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
universe u
variable {X : Scheme.{u}} {M N : X.Modules}

theorem nativeActualAffineQC_kernel (g : M ⟶ N)
    (hM : nativeActualAffineQC X M) (hN : nativeActualAffineQC X N) :
    nativeActualAffineQC X (kernel g) := by
  intro A j hj a
  let κ : ∀ i : Unit, Spec ((fun _ : Unit => A) i) ⟶ X := fun _ => j
  letI : ∀ i, IsOpenImmersion (κ i) := fun _ => hj
  let b : Σ _ : Unit, A := ⟨(),a⟩
  let V := nativeActualChartBasicOpen j a
  let h := nativeActualChartBasicOpen_le j a
  let p := Submonoid.powers ((nativeActualChartRingIso j).inv a)
  have ringLoc : NativeActualRingLocalizes j.opensRange V h p :=
    nativeActualAtlasBasic_ringLocalizes (A := fun _ : Unit => A) κ b
  exact nativeActualModuleKernel_localizes_of_localizingSections g j.opensRange V h p
    ringLoc (hM j a) (hN j a)

#print axioms nativeActualAffineQC_kernel
end HigherReconstruction.D5ActualAffine
end
