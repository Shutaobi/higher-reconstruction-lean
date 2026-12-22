import D5ActualOriginalSameUExtTwistedKernel
import D5ActualOriginalCechAugmentationAllOpenCycles
import D5ActualModuleUniqueSectionFactorMorphism

/-! The quotient arrow of the actual twisted module. On each open
its original T section is precisely the unique augmented preimage
of the second coordinate of the same kernel. Epi will require the
cocycle and local sections; it is not asserted here. -/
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
local notation "a₀" => nativeD5OriginalCechModuleAugmentation K T
local notation "p₂" => nativeD5OriginalSameUExtTwistedKernel_snd K T c

private theorem nativeD5OriginalSameUExtQuotient_preimage
    (V : (literalSixChartScheme K).Opensᵒᵖ) (z : chartSections V.unop E) :
    ∃ x : chartSections V.unop T, (a₀).val.app V x = (p₂).val.app V z := by
  let y : NativeD5OriginalCechSectionSlots K T V.unop 0 := (p₂).val.app V z
  have hz := congrArg
    (fun f : E ⟶ nativeD5OriginalCechProductModuleSheaf K T 1 => f.val.app V z)
    (nativeD5OriginalSameUExtTwistedKernel_right_zero K T c)
  change (nativeD5OriginalCechModuleDifferential K T 0).val.app V y =
    (0 : NativeD5OriginalCechSectionSlots K T V.unop 1) at hz
  have hy : nativeD5OriginalCechSectionDifferential K T V.unop 0 y = 0 :=
    (nativeD5OriginalCechModuleDifferential_sections K T 0 V.unop y).symm.trans hz
  obtain ⟨x, hx, _⟩ := nativeD5OriginalCechSectionAugmentation_preimageUnique K T V.unop y hy
  exact ⟨x, (nativeD5OriginalCechModuleAugmentation_sections K T V.unop x).trans hx⟩

private theorem nativeD5OriginalSameUExtQuotient_augInjective
    (V : (literalSixChartScheme K).Opensᵒᵖ) :
    Function.Injective (fun y : chartSections V.unop T => (a₀).val.app V y) :=
  nativeD5OriginalCechSectionAugmentation_injective K T V.unop

def nativeD5OriginalSameUExtQuotient : E ⟶ T :=
  nativeActualModuleUniqueSectionFactor a₀ p₂
    (nativeD5OriginalSameUExtQuotient_preimage K T c)
    (nativeD5OriginalSameUExtQuotient_augInjective K T)

theorem nativeD5OriginalSameUExtQuotient_aug :
    nativeD5OriginalSameUExtQuotient K T c ≫ a₀ = p₂ :=
  nativeActualModuleUniqueSectionFactor_commutes a₀ p₂
    (nativeD5OriginalSameUExtQuotient_preimage K T c)
    (nativeD5OriginalSameUExtQuotient_augInjective K T)

#print axioms nativeD5OriginalSameUExtQuotient
#print axioms nativeD5OriginalSameUExtQuotient_aug
end HigherReconstruction.D5ActualAffine
end
