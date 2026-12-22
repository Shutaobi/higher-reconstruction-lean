import D5ActualNativeSixEndPushFromTwoPrincipalWitnesses
import D5ActualOriginalSourceReflexivityFromAugmentation
import D5ActualFiniteGlobalSectionsFromAugmentation

/-! The native completed End push from the same two affine inverse
charts and the same finite augmented complex and duality. The
module of global sections is finite-presented by the original
free column, not by a global projectivity assumption. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMSixCompletedGlued HROriginalKMSixCompletedContraction
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem nativeD5CompletedEndPush_bijective_of_actual_augmentation_and_two_cuts
    [IsNoetherianRing (Local.BaseRing c)]
    {E : Type u} [Ring E] [Algebra (Local.BaseRing c) E]
    {N : ℕ → Type u} [∀ n : ℕ, AddCommGroup (N n)] [∀ n : ℕ, Module (Local.BaseRing c) (N n)]
    {d₀ : E →ₗ[Local.BaseRing c] N 0} {d : ∀ n : ℕ, N n →ₗ[Local.BaseRing c] N (n+1)}
    (T : (originalSixCompletedGlued K c i hi).Modules)
    (point : ∀ q, NativeActualTPointwiseSplit T (nativeD5CompletedSixOrderedAtlas K c i hi q))
    (j : nativeStructureModule (originalSixCompletedGlued K c i hi) ⟶ T)
    (p : T ⟶ nativeStructureModule (originalSixCompletedGlued K c i hi))
    (split : j ≫ p = 𝟙 _)
    (y : NativeActualContractionPrincipalWitness (originalSixCompletedContraction K c i hi) (Local.dy c))
    (z : NativeActualContractionPrincipalWitness (originalSixCompletedContraction K c i hi) (Local.dz c)) :
    let a := nativeActualContractionGammaHom (originalSixCompletedContraction K c i hi)
    letI : Algebra (Local.BaseRing c) (End T) := nativeActualGlobalEndBaseAlgebra a T
    ∀ (aug : End T →ₐ[Local.BaseRing c] E) (inj : Function.Injective aug)
      (_ : Module.Finite (Local.BaseRing c) aug.range) (_ : Augmented (M := N) aug.toLinearMap d₀ d)
      {F : Trace.Frame (Local.BaseRing c) E} {H : ∀ n, Trace.Frame (Local.BaseRing c) (N n)}
      {Ext : ℕ → Type*}
      (_ : Nonempty (Trace.ProperDuality (R := Local.BaseRing c) (M := N)
        F H (↥aug.range) Ext d₀ d)),
      Function.Bijective (nativeActualGlobalEndPush a T) := by
  let a := nativeActualContractionGammaHom (originalSixCompletedContraction K c i hi)
  letI : Algebra (Local.BaseRing c) (End T) := nativeActualGlobalEndBaseAlgebra a T
  letI : Module (Local.BaseRing c) (NativeActualGlobalSections T) := nativeActualGlobalSectionBaseModule a T
  intro aug inj finite ac F H Ext du
  letI : Module.Finite (Local.BaseRing c) (↥aug.range) := finite
  have refl : Module.IsReflexive (Local.BaseRing c) (End T) :=
    originalSource_reflexive_of_exact_augmentation aug inj ac du
  have fp : Module.FinitePresentation (Local.BaseRing c) (NativeActualGlobalSections T) :=
    nativeActualGlobalSections_finitelyPresented_of_augmentation_range a j p split aug inj finite
  exact nativeD5CompletedEndPush_bijective_of_two_principal_witnesses
    K c i hi T point j p split y z refl fp

#print axioms nativeD5CompletedEndPush_bijective_of_actual_augmentation_and_two_cuts
end HigherReconstruction.D5ActualAffine
end
