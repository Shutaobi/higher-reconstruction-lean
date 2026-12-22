import D5ActualOriginalSameUExtInclusionArrow
import D5ActualOriginalSameUExtQuotientArrow
import D5ActualOriginalCechModuleAugmentationMono

/-! The two true projections detect maps to the original twisted
kernel. The exact inclusion is monic and its composite with the
exact quotient is zero, independently of the cocycle condition. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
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

theorem nativeD5OriginalSameUExtKernel_hom_ext {A : (literalSixChartScheme K).Modules}
    (f g : A ⟶ E) (h₁ : f ≫ p₁ = g ≫ p₁) (h₂ : f ≫ p₂ = g ≫ p₂) : f = g := by
  apply (cancel_mono (kernel.ι (nativeD5OriginalSameUExtTwistedBlock K T c))).mp
  apply Limits.prod.hom_ext
  · simpa only [Category.assoc, nativeD5OriginalSameUExtTwistedKernel_fst] using h₁
  · simpa only [Category.assoc, nativeD5OriginalSameUExtTwistedKernel_snd] using h₂

theorem nativeD5OriginalSameUExtInclusion_mono : Mono ι := by
  letI : Mono a₀ := nativeD5OriginalCechModuleAugmentation_mono K T
  constructor
  intro A f g eq
  apply (cancel_mono a₀).mp
  rw [← nativeD5OriginalSameUExtInclusion_fst K T c, ← Category.assoc, ← Category.assoc]
  exact congrArg (fun j : A ⟶ E => j ≫ p₁) eq

theorem nativeD5OriginalSameUExtInclusion_comp_quotient_zero : ι ≫ q = 0 := by
  letI : Mono a₀ := nativeD5OriginalCechModuleAugmentation_mono K T
  apply (cancel_mono a₀).mp
  rw [Category.assoc, nativeD5OriginalSameUExtQuotient_aug,
    nativeD5OriginalSameUExtInclusion_snd, zero_comp]

#print axioms nativeD5OriginalSameUExtKernel_hom_ext
#print axioms nativeD5OriginalSameUExtInclusion_mono
#print axioms nativeD5OriginalSameUExtInclusion_comp_quotient_zero
end HigherReconstruction.D5ActualAffine
end
