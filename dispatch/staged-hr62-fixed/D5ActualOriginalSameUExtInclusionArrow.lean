import D5ActualOriginalSameUExtTwistedKernel
import D5ActualOriginalCechModuleChainEquations

/-! The subobject arrow of the actual twisted matrix kernel is the
actual first augmentation and zero in the second coordinate. The
two projections of the same native arrow are read separately. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)
variable (c : NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T) ⊤ 1)

local notation "C₀" => nativeD5OriginalCechProductModuleSheaf K T 0
local notation "C₁" => nativeD5OriginalCechProductModuleSheaf K T 1

private def nativeD5OriginalSameUExtInclusionPair : T ⟶ C₀ ⨯ C₀ :=
  Limits.prod.lift (nativeD5OriginalCechModuleAugmentation K T) (0 : T ⟶ C₀)

private theorem nativeD5OriginalSameUExtInclusionPair_zero :
    nativeD5OriginalSameUExtInclusionPair K T ≫ nativeD5OriginalSameUExtTwistedBlock K T c = 0 := by
  let P := nativeD5OriginalSameUExtInclusionPair K T
  let a := nativeD5OriginalCechModuleAugmentation K T
  let d := nativeD5OriginalCechModuleDifferential K T 0
  let L := nativeD5OriginalSameUExtTwistMorph K T c
  let f : C₀ ⨯ C₀ ⟶ C₀ := Limits.prod.fst
  let s : C₀ ⨯ C₀ ⟶ C₀ := Limits.prod.snd
  have hp : P ≫ f = a := Limits.prod.lift_fst _ _
  have hq : P ≫ s = 0 := Limits.prod.lift_snd _ _
  apply Limits.prod.hom_ext
  · rw [Category.assoc, nativeD5OriginalSameUExtTwistedBlock_fst, Preadditive.comp_sub]
    change P ≫ (f ≫ d) - P ≫ (s ≫ L) = _
    rw [← Category.assoc P f d, ← Category.assoc P s L, hp, hq,
      nativeD5OriginalCechModuleAugmentation_comp_differential_zero K T]
    simp only [zero_comp, sub_zero]
  · rw [Category.assoc, nativeD5OriginalSameUExtTwistedBlock_snd]
    change P ≫ (s ≫ d) = _
    rw [← Category.assoc P s d, hq, zero_comp, zero_comp]

def nativeD5OriginalSameUExtInclusion : T ⟶ nativeD5OriginalSameUExtTwistedKernel K T c :=
  kernel.lift (nativeD5OriginalSameUExtTwistedBlock K T c) (nativeD5OriginalSameUExtInclusionPair K T)
    (nativeD5OriginalSameUExtInclusionPair_zero K T c)

theorem nativeD5OriginalSameUExtInclusion_fst :
    nativeD5OriginalSameUExtInclusion K T c ≫ nativeD5OriginalSameUExtTwistedKernel_fst K T c =
      nativeD5OriginalCechModuleAugmentation K T := by
  rw [nativeD5OriginalSameUExtTwistedKernel_fst, ← Category.assoc,
    nativeD5OriginalSameUExtInclusion, kernel.lift_ι]
  exact Limits.prod.lift_fst _ _

theorem nativeD5OriginalSameUExtInclusion_snd :
    nativeD5OriginalSameUExtInclusion K T c ≫ nativeD5OriginalSameUExtTwistedKernel_snd K T c = 0 := by
  rw [nativeD5OriginalSameUExtTwistedKernel_snd, ← Category.assoc,
    nativeD5OriginalSameUExtInclusion, kernel.lift_ι]
  exact Limits.prod.lift_snd _ _

#print axioms nativeD5OriginalSameUExtInclusion
#print axioms nativeD5OriginalSameUExtInclusion_fst
#print axioms nativeD5OriginalSameUExtInclusion_snd
end HigherReconstruction.D5ActualAffine
end
