import D5ActualOriginalSameUExtQuotientArrow
import D5ActualOriginalCechModuleChainEquations
import D5ActualOriginalCechModuleAugmentationMono

/-! The actual first-coordinate equation yields a splitting arrow of
the actual twisted kernel against its literal quotient. This step
does not claim such a first-coordinate morphism exists on its own. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue

universe u
variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)
variable (c : NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T) ⊤ 1)

local notation "C₀" => nativeD5OriginalCechProductModuleSheaf K T 0
local notation "C₁" => nativeD5OriginalCechProductModuleSheaf K T 1
local notation "a₀" => nativeD5OriginalCechModuleAugmentation K T
local notation "d₀" => nativeD5OriginalCechModuleDifferential K T 0
local notation "L" => nativeD5OriginalSameUExtTwistMorph K T c

theorem nativeD5OriginalSameUExt_split_of_firstCoordinate
    (F : T ⟶ C₀) (hF : F ≫ d₀ = a₀ ≫ L) :
    ∃ k : T ⟶ nativeD5OriginalSameUExtTwistedKernel K T c,
      k ≫ nativeD5OriginalSameUExtQuotient K T c = 𝟙 T := by
  let D := nativeD5OriginalSameUExtTwistedBlock K T c
  let P : T ⟶ C₀ ⨯ C₀ := Limits.prod.lift F a₀
  let fst₀ : C₀ ⨯ C₀ ⟶ C₀ := Limits.prod.fst
  let snd₀ : C₀ ⨯ C₀ ⟶ C₀ := Limits.prod.snd
  let fst₁ : C₁ ⨯ C₁ ⟶ C₁ := Limits.prod.fst
  let snd₁ : C₁ ⨯ C₁ ⟶ C₁ := Limits.prod.snd
  have p₁ : P ≫ fst₀ = F := Limits.prod.lift_fst _ _
  have p₂ : P ≫ snd₀ = a₀ := Limits.prod.lift_snd _ _
  have e₁ : D ≫ fst₁ = (fst₀ ≫ d₀) - (snd₀ ≫ L) :=
    nativeD5OriginalSameUExtTwistedBlock_fst K T c
  have e₂ : D ≫ snd₁ = snd₀ ≫ d₀ := nativeD5OriginalSameUExtTwistedBlock_snd K T c
  have hz : P ≫ D = 0 := by
    apply Limits.prod.hom_ext
    · change (P ≫ D) ≫ fst₁ = 0 ≫ fst₁
      calc
        _ = P ≫ (D ≫ fst₁) := Category.assoc _ _ _
        _ = P ≫ ((fst₀ ≫ d₀) - (snd₀ ≫ L)) := congrArg (fun e : C₀ ⨯ C₀ ⟶ C₁ => P ≫ e) e₁
        _ = ((P ≫ fst₀) ≫ d₀) - ((P ≫ snd₀) ≫ L) := by
          simp only [Preadditive.comp_sub, Category.assoc]
        _ = 0 := by rw [p₁, p₂, hF, sub_self]
        _ = _ := zero_comp.symm
    · change (P ≫ D) ≫ snd₁ = 0 ≫ snd₁
      calc
        _ = P ≫ (D ≫ snd₁) := Category.assoc _ _ _
        _ = P ≫ snd₀ ≫ d₀ := congrArg (fun e : C₀ ⨯ C₀ ⟶ C₁ => P ≫ e) e₂
        _ = a₀ ≫ d₀ := by rw [← Category.assoc, p₂]
        _ = 0 := nativeD5OriginalCechModuleAugmentation_comp_differential_zero K T
        _ = _ := zero_comp.symm
  let k := kernel.lift D P hz
  have h₂ : k ≫ nativeD5OriginalSameUExtTwistedKernel_snd K T c = a₀ := by
    change k ≫ kernel.ι D ≫ snd₀ = a₀
    rw [← Category.assoc, kernel.lift_ι]
    exact p₂
  refine ⟨k, ?_⟩
  letI : Mono a₀ := nativeD5OriginalCechModuleAugmentation_mono K T
  apply (cancel_mono a₀).mp
  calc
    _ = k ≫ (nativeD5OriginalSameUExtQuotient K T c ≫ a₀) := Category.assoc _ _ _
    _ = k ≫ nativeD5OriginalSameUExtTwistedKernel_snd K T c :=
      congrArg (fun e : nativeD5OriginalSameUExtTwistedKernel K T c ⟶ C₀ => k ≫ e)
        (nativeD5OriginalSameUExtQuotient_aug K T c)
    _ = a₀ := h₂
    _ = _ := (Category.id_comp a₀).symm

#print axioms nativeD5OriginalSameUExt_split_of_firstCoordinate
end HigherReconstruction.D5ActualAffine
end
