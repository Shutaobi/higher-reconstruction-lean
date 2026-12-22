import D5ActualOriginalSameUExtQuotientArrow
import D5ActualOriginalSameUExtKernelSectionPair
import D5ActualOriginalSameUExtAnchorLocalSolution
import D5ActualModuleEpiOfCoverSectionLifts

/-! For the actual End(T) cocycle, the quotient of its original
twisted kernel is epi. Local preimages use only the original six
opens, and the sheaf separation argument proves genuine epi. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)
variable (c : NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T) ⊤ 1)

theorem nativeD5OriginalSameUExtQuotient_epi
    (closed : nativeD5OriginalEndSheafTopDifferential K T 1 c = 0) :
    Epi (nativeD5OriginalSameUExtQuotient K T c) := by
  let E := nativeD5OriginalSameUExtTwistedKernel K T c
  let C := nativeD5OriginalCechProductModuleSheaf K T 0
  let U (V : (literalSixChartScheme K).Opens) (a : Fin 6) :=
    V ⊓ nativeD5OriginalSixOrderedAtlas K a
  let inc (V : (literalSixChartScheme K).Opens) (a : Fin 6) : U V a ≤ V := inf_le_left
  have cover (V : (literalSixChartScheme K).Opens) : V ≤ ⨆ a, U V a := by
    intro p hp
    have top : p ∈ (⨆ a : Fin 6, nativeD5OriginalSixOrderedAtlas K a) := by
      simp [nativeD5OriginalSixOrderedAtlas_cover K]
    obtain ⟨a, ha⟩ := TopologicalSpace.Opens.mem_iSup.mp top
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨a, ⟨hp, ha⟩⟩
  apply nativeActualModule_epi_of_cover_section_lifts (nativeD5OriginalSameUExtQuotient K T c) U inc cover
  intro V z a
  let W := U V a
  let u := nativeActualSectionsRestriction V W (inc V a) T z
  let y := nativeD5OriginalCechSectionAugmentation K T W u
  obtain ⟨x, hx, hy⟩ := nativeD5OriginalSameUExtTwistedBlock_anchoredSolutions K T W c closed a inf_le_right u
  obtain ⟨w, _, hs⟩ := nativeD5OriginalSameUExtKernel_sectionOfPair K T c W x y hx hy
  refine ⟨w, nativeD5OriginalCechSectionAugmentation_injective K T W ?_⟩
  exact (congrArg (fun f : E ⟶ C => f.val.app (op W) w)
    (nativeD5OriginalSameUExtQuotient_aug K T c)).trans hs

#print axioms nativeD5OriginalSameUExtQuotient_epi
end HigherReconstruction.D5ActualAffine
end
