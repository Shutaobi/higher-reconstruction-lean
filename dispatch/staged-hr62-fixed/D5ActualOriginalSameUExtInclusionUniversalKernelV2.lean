import D5ActualOriginalSameUExtKernelUniqueness
import D5ActualOriginalCechAugmentationAllOpenCycles
import D5ActualModuleUniqueSectionFactorMorphism

/-! The actual original inclusion has the universal property of the
kernel of the actual quotient. For every competing map, its first
coordinate is an augmented cycle and hence uniquely comes from
the same T. No split or tilting hypothesis is used. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)
variable (c : NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T) ⊤ 1)

local notation "E" => nativeD5OriginalSameUExtTwistedKernel K T c
local notation "ι" => nativeD5OriginalSameUExtInclusion K T c
local notation "q" => nativeD5OriginalSameUExtQuotient K T c
local notation "p₁" => nativeD5OriginalSameUExtTwistedKernel_fst K T c
local notation "p₂" => nativeD5OriginalSameUExtTwistedKernel_snd K T c
local notation "a₀" => nativeD5OriginalCechModuleAugmentation K T
local notation "C₀" => nativeD5OriginalCechProductModuleSheaf K T 0
local notation "C₁" => nativeD5OriginalCechProductModuleSheaf K T 1
local notation "d" => nativeD5OriginalCechModuleDifferential K T 0

theorem nativeD5OriginalSameUExtInclusion_existsUnique_kernelFactor
    {A : (literalSixChartScheme K).Modules} (f : A ⟶ E) (hz : f ≫ q = 0) :
    ∃! l : A ⟶ T, l ≫ ι = f := by
  let F : A ⟶ C₀ := f ≫ p₁
  have h₂ : f ≫ p₂ = 0 := by
    rw [← nativeD5OriginalSameUExtQuotient_aug K T c, ← Category.assoc, hz, zero_comp]
  have hF : F ≫ d = 0 := by
    change (f ≫ p₁) ≫ d = 0
    rw [Category.assoc, nativeD5OriginalSameUExtTwistedKernel_left_eq,
      ← Category.assoc, h₂, zero_comp]
  have pre (V : (literalSixChartScheme K).Opensᵒᵖ) (z : chartSections V.unop A) :
      ∃ x : chartSections V.unop T, (a₀).val.app V x = F.val.app V z := by
    let y : NativeD5OriginalCechSectionSlots K T V.unop 0 := F.val.app V z
    have hy : nativeD5OriginalCechSectionDifferential K T V.unop 0 y = 0 :=
      (nativeD5OriginalCechModuleDifferential_sections K T 0 V.unop y).symm.trans
        (congrArg (fun g : A ⟶ C₁ => g.val.app V z) hF)
    obtain ⟨x, hx, _⟩ := nativeD5OriginalCechSectionAugmentation_preimageUnique K T V.unop y hy
    exact ⟨x, (nativeD5OriginalCechModuleAugmentation_sections K T V.unop x).trans hx⟩
  have inj (V : (literalSixChartScheme K).Opensᵒᵖ) :
      Function.Injective (fun z : chartSections V.unop T => (a₀).val.app V z) :=
    nativeD5OriginalCechSectionAugmentation_injective K T V.unop
  let l := nativeActualModuleUniqueSectionFactor a₀ F pre inj
  have hl : l ≫ a₀ = F := nativeActualModuleUniqueSectionFactor_commutes a₀ F pre inj
  have read : l ≫ ι = f := by
    apply nativeD5OriginalSameUExtKernel_hom_ext K T c
    · rw [Category.assoc, nativeD5OriginalSameUExtInclusion_fst]
      exact hl
    · rw [Category.assoc, nativeD5OriginalSameUExtInclusion_snd, comp_zero, h₂]
  letI : Mono ι := nativeD5OriginalSameUExtInclusion_mono K T c
  exact ⟨l, read, fun v hv => (cancel_mono ι).mp (hv.trans read.symm)⟩

#print axioms nativeD5OriginalSameUExtInclusion_existsUnique_kernelFactor
end HigherReconstruction.D5ActualAffine
end
