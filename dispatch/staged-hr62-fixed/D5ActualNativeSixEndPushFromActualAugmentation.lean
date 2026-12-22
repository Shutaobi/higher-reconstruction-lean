import D5ActualNativeSixEndPushFromAugmentationAndCuts
import D5ActualCompletedDyDzFromExactOriginalContraction


/-! Apply the checked marked augmentation/duality argument with
the two actual completed chart witnesses, obtained from the original
dy and dz contractions. The remaining assumptions are literally the
finite augmented exact complex and proper duality of the same T. -/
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

theorem nativeD5CompletedEndPush_bijective_of_actual_augmentation
    [IsNoetherianRing (Local.BaseRing c)]
    {E : Type u} [Ring E] [Algebra (Local.BaseRing c) E]
    {N : ℕ → Type u} [∀ n : ℕ, AddCommGroup (N n)] [∀ n : ℕ, Module (Local.BaseRing c) (N n)]
    {d₀ : E →ₗ[Local.BaseRing c] N 0} {d : ∀ n : ℕ, N n →ₗ[Local.BaseRing c] N (n+1)}
    (T : (originalSixCompletedGlued K c i hi).Modules)
    (point : ∀ q, NativeActualTPointwiseSplit T (nativeD5CompletedSixOrderedAtlas K c i hi q))
    (j : nativeStructureModule (originalSixCompletedGlued K c i hi) ⟶ T)
    (p : T ⟶ nativeStructureModule (originalSixCompletedGlued K c i hi))
    (split : j ≫ p = 𝟙 _) :
    let a := nativeActualContractionGammaHom (originalSixCompletedContraction K c i hi)
    letI : Algebra (Local.BaseRing c) (End T) := nativeActualGlobalEndBaseAlgebra a T
    ∀ (aug : End T →ₐ[Local.BaseRing c] E) (_inj : Function.Injective aug)
      (_ : Module.Finite (Local.BaseRing c) aug.range) (_ : Augmented (M := N) aug.toLinearMap d₀ d)
      {F : Trace.Frame (Local.BaseRing c) E} {H : ∀ n, Trace.Frame (Local.BaseRing c) (N n)}
      {Ext : ℕ → Type*}
      (_ : Nonempty (Trace.ProperDuality (R := Local.BaseRing c) (M := N)
        F H (↥aug.range) Ext d₀ d)),
      Function.Bijective (nativeActualGlobalEndPush a T) := by
  intro a aug inj finite ac F H Ext du
  let y := Classical.choice (nativeD5Completed_actual_dy_principalWitness K c i hi)
  let z := Classical.choice (nativeD5Completed_actual_dz_principalWitness K c i hi)
  exact nativeD5CompletedEndPush_bijective_of_actual_augmentation_and_two_cuts K c i hi
    T point j p split y z aug inj finite ac du

#print axioms nativeD5CompletedEndPush_bijective_of_actual_augmentation
end HigherReconstruction.D5ActualAffine
end
