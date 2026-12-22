import D5ActualOriginalOldSameUExtReflectedAnchoredQuotient
import D5ActualChartLocalFiniteLiftNaturality
import D5ActualChartLocalFiniteLiftRightInverse
import D5ActualModuleSelfExtensionKernelSections

/-! A single actual finite frame on the old inverse anchor
produces a restriction-compatible local section of the true
old quotient. The literal old inclusion is its kernel on the
same opens. Neither the chosen bundle's global projectivity
nor any derived category is used in this local construction. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement
universe u v

variable (K : Type u) [Field K] [CharZero K] (U : (independentOldRawScheme K).Modules)
local notation "T₀" =>
  NativeD5NamedOldGraphInput.nativeChosenBundle (nativeD5IndependentOldActualGraphInput K) U
variable (c : NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T₀) ⊤ 1)
variable (closed : nativeD5OriginalEndSheafTopDifferential K T₀ 1 c = 0)

theorem nativeD5OriginalOldSameUExtReflected_finiteFrameLocalSplit
    {I : Type v} [Fintype I] [DecidableEq I]
    (V : (literalSixChartScheme K).Opens)
    (a : Fin 6) (ha : V ≤ nativeD5OriginalSixOrderedAtlas K a)
    (P : NativeActualChartFreeRetract U (nativeD5OriginalOldOpenOfNative K V) I) :
    let R := nativeD5OriginalOldSameUExtOrdinaryReflected K U c closed
    let W := nativeD5OriginalOldOpenOfNative K V
    ∃ s : ∀ (L : (independentOldRawScheme K).Opens) (_ : L ≤ W),
        chartSections L U →ₗ[chartRing L] chartSections L R.middle,
      (∀ L hL (x : chartSections L U), R.quotient.val.app (op L) (s L hL x) = x) ∧
      (∀ L B (hL : L ≤ W) (hB : B ≤ L) (x : chartSections L U),
        nativeActualSectionsRestriction L B hB R.middle (s L hL x) =
          s B (hB.trans hL) (nativeActualSectionsRestriction L B hB U x)) ∧
      (∀ (L : (independentOldRawScheme K).Opens) (z : chartSections L R.middle),
        R.quotient.val.app (op L) z = 0 ↔
          ∃ x : chartSections L U, R.inclusion.val.app (op L) x = z) := by
  let R := nativeD5OriginalOldSameUExtOrdinaryReflected K U c closed
  obtain ⟨w, hw⟩ := nativeActualChartProjectedFrameVector_lifts P R.quotient
    (nativeD5OriginalOldSameUExtReflected_anchoredQuotientSurjective K U c closed V a ha)
  refine ⟨fun L hL => nativeActualChartLocalFiniteLift P w L hL, ?_, ?_, ?_⟩
  · intro L hL x
    exact nativeActualChartLocalFiniteLift_rightInverse P R.quotient w hw L hL x
  · intro L B hL hB x
    exact nativeActualChartLocalFiniteLift_natural P w hL hB x
  · intro L z
    exact NativeActualModuleSelfExtension.section_kernel_iff R (op L) z

#print axioms nativeD5OriginalOldSameUExtReflected_finiteFrameLocalSplit
end HigherReconstruction.D5ActualAffine
end
