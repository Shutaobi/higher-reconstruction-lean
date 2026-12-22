import D5ActualCechSignedTraceReflexiveInput
import D5ActualCompletedDyDzFromExactOriginalContraction
import D5ActualOriginalSixCechOverlapData
import D5ActualFiniteGlobalSectionsFromAugmentation
import D5ActualCompletedNoetherianInput0316

/-! The zero-degree crepant proper duality read for the exact six
completed original charts suffices for the original literal End
push. It uses the same T, chartwise trace duals, actual marked
split, and the two proved principal cuts; no whole-chart
freeness, arbitrary replacement Frame, or assumed Off witness. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMSixCompletedGlued HROriginalKMSixCompletedContraction
open HROriginalKMCompletedNoetherianInput
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

private abbrev completedD5GammaBase :
    Local.BaseRing c →+* chartRing (⊤ : (originalSixCompletedGlued K c i hi).Opens) :=
  nativeActualContractionGammaHom (originalSixCompletedContraction K c i hi)

private abbrev completedD5EndBaseAlgebra (T : (originalSixCompletedGlued K c i hi).Modules) :
    Algebra (Local.BaseRing c) (End T) :=
  nativeActualGlobalEndBaseAlgebra (completedD5GammaBase K c i hi) T

def nativeD5CompletedActualTraceZeroCycles
    (T : (originalSixCompletedGlued K c i hi).Modules)
    (point : ∀ s, NativeActualTPointwiseSplit T (nativeD5CompletedSixOrderedAtlas K c i hi s)) :
    letI : ∀ s, Module (Local.BaseRing c)
        (NativeActualCechCovectorSlot (nativeD5CompletedSixOrderedAtlas K c i hi) T s) :=
      fun s => nativeActualCechCovectorBaseModule (completedD5GammaBase K c i hi)
        (nativeD5CompletedSixOrderedAtlas K c i hi) T s
    Submodule (Local.BaseRing c)
      (Slots (NativeActualCechCovectorSlot (nativeD5CompletedSixOrderedAtlas K c i hi) T) 0) := by
  let a := completedD5GammaBase K c i hi
  let U := nativeD5CompletedSixOrderedAtlas K c i hi
  letI : ∀ s, Module (Local.BaseRing c) (NativeActualCechCovectorSlot U T s) :=
    fun s => nativeActualCechCovectorBaseModule a U T s
  exact (nativeD5CompletedSixLocalizedFaces K c i hi T point).actualDualZeroCycles a

theorem nativeD5CompletedEndPush_bijective_of_named_actual_duality_zero
    (tag0316 : AdicCompletionNoetherian0316.{u})
    (T : (originalSixCompletedGlued K c i hi).Modules)
    (point : ∀ s, NativeActualTPointwiseSplit T (nativeD5CompletedSixOrderedAtlas K c i hi s))
    (j : nativeStructureModule (originalSixCompletedGlued K c i hi) ⟶ T)
    (p : T ⟶ nativeStructureModule (originalSixCompletedGlued K c i hi))
    (split : j ≫ p = 𝟙 _)
    (fin : letI := completedD5EndBaseAlgebra K c i hi T
      Module.Finite (Local.BaseRing c) (End T))
    (du : letI := completedD5EndBaseAlgebra K c i hi T
      letI : ∀ s, Module (Local.BaseRing c)
          (NativeActualCechCovectorSlot (nativeD5CompletedSixOrderedAtlas K c i hi) T s) :=
        fun s => nativeActualCechCovectorBaseModule (completedD5GammaBase K c i hi)
          (nativeD5CompletedSixOrderedAtlas K c i hi) T s
      Nonempty (Module.Dual (Local.BaseRing c) (End T) ≃ₗ[Local.BaseRing c]
        ↥(nativeD5CompletedActualTraceZeroCycles K c i hi T point))) :
    Function.Bijective (nativeActualGlobalEndPush (completedD5GammaBase K c i hi) T) := by
  letI : IsNoetherianRing (Local.BaseRing c) := actualD5CompletedTarget_noetherian_of_tag0316 c tag0316
  let a := completedD5GammaBase K c i hi
  let I := nativeD5CompletedSixLocalizedFaces K c i hi T point
  letI : Algebra (Local.BaseRing c) (End T) := completedD5EndBaseAlgebra K c i hi T
  letI : Module (Local.BaseRing c) (NativeActualGlobalSections T) := nativeActualGlobalSectionBaseModule a T
  letI : Module.Finite (Local.BaseRing c) (NativeActualGlobalSections T) :=
    nativeActualGlobalSections_finite_of_original_split a j p split fin
  have fp : Module.FinitePresentation (Local.BaseRing c) (NativeActualGlobalSections T) :=
    Module.finitePresentation_of_finite (Local.BaseRing c) (NativeActualGlobalSections T)
  have r : Module.IsReflexive (Local.BaseRing c) (End T) :=
    I.reflexive_of_proper_duality_on_actual_trace_zero a (nativeD5CompletedSixOrderedAtlas_cover K c i hi)
      (nativeD5CompletedSixCechZeroOverlap K c i hi T point) fin du
  let y := Classical.choice (nativeD5Completed_actual_dy_principalWitness K c i hi)
  let z := Classical.choice (nativeD5Completed_actual_dz_principalWitness K c i hi)
  exact nativeD5CompletedEndPush_bijective_of_two_principal_witnesses K c i hi T point j p split y z r fp

#print axioms nativeD5CompletedActualTraceZeroCycles
#print axioms nativeD5CompletedEndPush_bijective_of_named_actual_duality_zero
end HigherReconstruction.D5ActualAffine
end
