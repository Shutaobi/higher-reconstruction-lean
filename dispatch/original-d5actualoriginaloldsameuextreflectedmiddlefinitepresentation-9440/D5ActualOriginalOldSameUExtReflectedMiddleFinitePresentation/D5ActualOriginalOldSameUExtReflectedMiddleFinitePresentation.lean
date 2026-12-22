import D5ActualOriginalOldSameUExtReflectedAnchoredQuotient
import D5ActualModuleSelfExtensionKernelSections
import D5ActualModuleMonoSectionInjectivity
import D5ActualOriginalOldSameUWindowFinitePresentation

/-! Finite presentation of the sections of the actual reflected middle
on its same old affine inside a chosen anchor. Use the original
section kernel and quotient, without choosing any section of q. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement
universe u

variable (K : Type u) [Field K] [CharZero K] (U : (independentOldRawScheme K).Modules)
local notation "T₀" =>
  NativeD5NamedOldGraphInput.nativeChosenBundle (nativeD5IndependentOldActualGraphInput K) U

theorem nativeD5OriginalOldSameUExtReflected_middleFinitePresentation
    (localRetracts : ∀ x : independentOldRawScheme K,
      ∃ (L : (independentOldRawScheme K).Opens) (_ : x ∈ L) (n : ℕ),
        Nonempty (NativeActualMeetFiniteStructureRetract U L (Fin n)))
    (c : NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T₀) ⊤ 1)
    (closed : nativeD5OriginalEndSheafTopDifferential K T₀ 1 c = 0)
    (V : (literalSixChartScheme K).Opens) (a : Fin 6) (ha : V ≤ nativeD5OriginalSixOrderedAtlas K a)
    (P : NativeActualSpecOpenPresentation (nativeD5OriginalOldOpenOfNative K V)) :
    let S := nativeD5OriginalOldSameUExtOrdinaryReflected K U c closed
    let W := nativeD5OriginalOldOpenOfNative K V
    Module.FinitePresentation (chartRing W) (chartSections W S.middle) := by
  let S := nativeD5OriginalOldSameUExtOrdinaryReflected K U c closed
  let W := nativeD5OriginalOldOpenOfNative K V
  let i : chartSections W U →ₗ[chartRing W] chartSections W S.middle :=
    (S.inclusion.val.app (op W)).hom
  let q : chartSections W S.middle →ₗ[chartRing W] chartSections W U :=
    (S.quotient.val.app (op W)).hom
  letI : Mono S.inclusion := S.mono_inclusion
  have hi : Function.Injective i := nativeActualModuleMono_sectionInjective S.inclusion (op W)
  have hq : Function.Surjective q :=
    nativeD5OriginalOldSameUExtReflected_anchoredQuotientSurjective K U c closed V a ha
  have he : LinearMap.range i = LinearMap.ker q := by
    ext z
    change (∃ x : chartSections W U, i x = z) ↔ q z = 0
    exact (NativeActualModuleSelfExtension.section_kernel_iff S (op W) z).symm
  letI : Module.FinitePresentation (chartRing W) (chartSections W U) :=
    nativeD5OriginalOldSameUWindow_finitePresentation K U localRetracts P
  have hr : Module.FinitePresentation (chartRing W) ↥(LinearMap.range i) :=
    Module.FinitePresentation.of_equiv (LinearEquiv.ofInjective i hi)
  let prop (L : Submodule (chartRing W) (chartSections W S.middle)) :=
    Module.FinitePresentation (chartRing W) ↥L
  letI : Module.FinitePresentation (chartRing W) ↥(LinearMap.ker q) :=
    (congrArg prop he).mp hr
  exact Module.finitePresentation_of_ker q hq

#print axioms nativeD5OriginalOldSameUExtReflected_middleFinitePresentation
end HigherReconstruction.D5ActualAffine
end
