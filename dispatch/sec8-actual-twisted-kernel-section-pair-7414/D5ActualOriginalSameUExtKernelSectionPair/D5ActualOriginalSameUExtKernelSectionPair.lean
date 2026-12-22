import D5ActualOriginalSameUExtTwistedKernel
import D5ActualModuleKernelSectionPreimage
import D5ActualModuleProductSectionPreimage
import D5ActualModuleProductSectionSeparated

/-! A literal solution pair of the actual twisted matrix gives a
section of its categorical kernel. These are the exact two
projection reads at the original open, not an alternate extension. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)
variable (c : NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T) ⊤ 1)

local notation "C₀" => nativeD5OriginalCechProductModuleSheaf K T 0
local notation "C₁" => nativeD5OriginalCechProductModuleSheaf K T 1

theorem nativeD5OriginalSameUExtKernel_sectionOfPair
    (V : (literalSixChartScheme K).Opens) (x y : NativeD5OriginalCechSectionSlots K T V 0)
    (hx : nativeD5OriginalCechSectionDifferential K T V 0 x = nativeD5OriginalSameUExtTwist K T c V y)
    (hy : nativeD5OriginalCechSectionDifferential K T V 0 y = 0) :
    ∃ z : chartSections V (nativeD5OriginalSameUExtTwistedKernel K T c),
      (nativeD5OriginalSameUExtTwistedKernel_fst K T c).val.app (op V) z = x ∧
      (nativeD5OriginalSameUExtTwistedKernel_snd K T c).val.app (op V) z = y := by
  let D := nativeD5OriginalSameUExtTwistedBlock K T c
  let d := nativeD5OriginalCechModuleDifferential K T 0
  let L := nativeD5OriginalSameUExtTwistMorph K T c
  let f₀ : C₀ ⨯ C₀ ⟶ C₀ := Limits.prod.fst
  let s₀ : C₀ ⨯ C₀ ⟶ C₀ := Limits.prod.snd
  let f₁ : C₁ ⨯ C₁ ⟶ C₁ := Limits.prod.fst
  let s₁ : C₁ ⨯ C₁ ⟶ C₁ := Limits.prod.snd
  obtain ⟨w, hw₁, hw₂⟩ := nativeActualModuleProduct_sectionPreimage C₀ C₀ (op V) x y
  have h₁ : f₁.val.app (op V) (D.val.app (op V) w) =
      d.val.app (op V) (f₀.val.app (op V) w) - L.val.app (op V) (s₀.val.app (op V) w) :=
    congrArg (fun g : C₀ ⨯ C₀ ⟶ C₁ => g.val.app (op V) w)
      (nativeD5OriginalSameUExtTwistedBlock_fst K T c)
  have h₂ : s₁.val.app (op V) (D.val.app (op V) w) = d.val.app (op V) (s₀.val.app (op V) w) :=
    congrArg (fun g : C₀ ⨯ C₀ ⟶ C₁ => g.val.app (op V) w)
      (nativeD5OriginalSameUExtTwistedBlock_snd K T c)
  have hx' : d.val.app (op V) x = L.val.app (op V) y :=
    (nativeD5OriginalCechModuleDifferential_sections K T 0 V x).trans
      (hx.trans (nativeD5OriginalSameUExtTwistMorph_sections K T c V y).symm)
  have hy' : d.val.app (op V) y = 0 :=
    (nativeD5OriginalCechModuleDifferential_sections K T 0 V y).trans hy
  have hD : D.val.app (op V) w = 0 := by
    apply nativeActualModuleProduct_sections_eq_of_projections C₁ C₁ (op V)
    · rw [h₁, hw₁, hw₂, hx', sub_self, map_zero]
    · rw [h₂, hw₂, hy', map_zero]
  obtain ⟨z, hz⟩ := nativeActualModuleKernel_sectionPreimage D (op V) w hD
  exact ⟨z, (congrArg (fun e => f₀.val.app (op V) e) hz).trans hw₁,
    (congrArg (fun e => s₀.val.app (op V) e) hz).trans hw₂⟩

#print axioms nativeD5OriginalSameUExtKernel_sectionOfPair
end HigherReconstruction.D5ActualAffine
end
