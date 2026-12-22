import D5ActualModuleKernelLiftEpiOfCoverPreimages
import D5ActualOriginalCechModuleChainEquations
import D5ActualOriginalCechAnchoredSectionLifts
import D5ActualOriginalFirstOrderedAtlas
import Mathlib.Algebra.Homology.ShortComplex.Basic

/-! The actual original augmented coefficient sheaf row, expressed
as genuine short complexes. On each original chart intersection
a kernel section has a preimage by the same anchor homotopy, so
the actual sheaf morphism into the kernel is epi. This is not
surjectivity on global sections or an acyclicity claim. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)

def nativeD5OriginalCechAugmentedShortComplex : ShortComplex ((literalSixChartScheme K).Modules) :=
  ShortComplex.mk (nativeD5OriginalCechModuleAugmentation K T) (nativeD5OriginalCechModuleDifferential K T 0)
    (nativeD5OriginalCechModuleAugmentation_comp_differential_zero K T)

def nativeD5OriginalCechPositiveShortComplex (n : ℕ) : ShortComplex ((literalSixChartScheme K).Modules) :=
  ShortComplex.mk (nativeD5OriginalCechModuleDifferential K T n) (nativeD5OriginalCechModuleDifferential K T (n + 1))
    (nativeD5OriginalCechModuleDifferential_square K T n)

private theorem nativeD5OriginalCech_originalMeetCover (V : (literalSixChartScheme K).Opens) :
    V ≤ ⨆ a : Fin 6, V ⊓ nativeD5OriginalSixOrderedAtlas K a := by
  intro x hx
  have top : x ∈ (⨆ a : Fin 6, nativeD5OriginalSixOrderedAtlas K a) := by
    simp [nativeD5OriginalSixOrderedAtlas_cover K]
  obtain ⟨a, ha⟩ := TopologicalSpace.Opens.mem_iSup.mp top
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨a, ⟨hx, ha⟩⟩

theorem nativeD5OriginalCechAugmentedShortComplex_epi_kernelLift :
    let S := nativeD5OriginalCechAugmentedShortComplex K T
    Epi (kernel.lift S.g S.f S.zero) := by
  apply nativeActualModule_kernelLift_epi_of_cover_preimages
    (nativeD5OriginalCechModuleAugmentation K T) (nativeD5OriginalCechModuleDifferential K T 0)
    (nativeD5OriginalCechModuleAugmentation_comp_differential_zero K T)
    (fun V (a : Fin 6) => V ⊓ nativeD5OriginalSixOrderedAtlas K a)
    (fun _ _ => inf_le_left) (nativeD5OriginalCech_originalMeetCover K)
  intro V a z hz
  let W := V ⊓ nativeD5OriginalSixOrderedAtlas K a
  let wa : W ≤ nativeD5OriginalSixOrderedAtlas K a := inf_le_right
  let c : NativeD5OriginalCechSectionSlots K T W 0 := z
  have closed : nativeD5OriginalCechSectionDifferential K T W 0 c = 0 :=
    (nativeD5OriginalCechModuleDifferential_sections K T 0 W c).symm.trans hz
  let y := nativeD5OriginalCechAnchorH_zero K T W a wa c
  exact ⟨y, (nativeD5OriginalCechModuleAugmentation_sections K T W y).trans
    (nativeD5OriginalCechAnchored_degreeZero_lift K T W a wa c closed)⟩

theorem nativeD5OriginalCechPositiveShortComplex_epi_kernelLift (n : ℕ) :
    let S := nativeD5OriginalCechPositiveShortComplex K T n
    Epi (kernel.lift S.g S.f S.zero) := by
  apply nativeActualModule_kernelLift_epi_of_cover_preimages
    (nativeD5OriginalCechModuleDifferential K T n) (nativeD5OriginalCechModuleDifferential K T (n + 1))
    (nativeD5OriginalCechModuleDifferential_square K T n)
    (fun V (a : Fin 6) => V ⊓ nativeD5OriginalSixOrderedAtlas K a)
    (fun _ _ => inf_le_left) (nativeD5OriginalCech_originalMeetCover K)
  intro V a z hz
  let W := V ⊓ nativeD5OriginalSixOrderedAtlas K a
  let wa : W ≤ nativeD5OriginalSixOrderedAtlas K a := inf_le_right
  let c : NativeD5OriginalCechSectionSlots K T W (n + 1) := z
  have closed : nativeD5OriginalCechSectionDifferential K T W (n + 1) c = 0 :=
    (nativeD5OriginalCechModuleDifferential_sections K T (n + 1) W c).symm.trans hz
  let y := nativeD5OriginalCechAnchorH_positive K T W a wa n c
  exact ⟨y, (nativeD5OriginalCechModuleDifferential_sections K T n W y).trans
    (nativeD5OriginalCechAnchored_positive_lift K T W a wa n c closed)⟩

#print axioms nativeD5OriginalCechAugmentedShortComplex_epi_kernelLift
#print axioms nativeD5OriginalCechPositiveShortComplex_epi_kernelLift
end HigherReconstruction.D5ActualAffine
end
