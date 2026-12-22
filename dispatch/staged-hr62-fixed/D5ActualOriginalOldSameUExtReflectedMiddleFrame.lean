import D5ActualOriginalOldSameUExtReflectedFrameLocalSplit
import D5ActualOriginalOldSameUExtReflectedInclusionSections
import D5ActualModuleSelfExtensionFrameViaSectionSplitting

/-! The original finite frame on a literal old inverse anchor
and the true local q lift give the frame of the actual 7433→7449
middle. A two-sided frame is produced whenever the given U frame
is two-sided. No global section of q is constructed. -/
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

theorem nativeD5OriginalOldSameUExtReflected_middleFrame
    {I : Type v} [Fintype I] [DecidableEq I]
    (V : (literalSixChartScheme K).Opens) (a : Fin 6)
    (ha : V ≤ nativeD5OriginalSixOrderedAtlas K a)
    (P : NativeActualChartFreeRetract U (nativeD5OriginalOldOpenOfNative K V) I) :
    let R := nativeD5OriginalOldSameUExtOrdinaryReflected K U c closed
    let W := nativeD5OriginalOldOpenOfNative K V
    ∃ PM : NativeActualChartFreeRetract R.middle W (I ⊕ I),
      (∀ (L : (independentOldRawScheme K).Opens) (hL : L ≤ W) (x : I → chartRing L),
        P.inclusion L hL (P.projection L hL x) = x) →
      ∀ (L : (independentOldRawScheme K).Opens) (hL : L ≤ W) (x : I ⊕ I → chartRing L),
        PM.inclusion L hL (PM.projection L hL x) = x := by
  let R := nativeD5OriginalOldSameUExtOrdinaryReflected K U c closed
  obtain ⟨s, q, natural, _⟩ := nativeD5OriginalOldSameUExtReflected_finiteFrameLocalSplit K U c closed V a ha P
  have hi (L : (independentOldRawScheme K).Opens) :
      Function.Injective (fun x : chartSections L U => R.inclusion.val.app (op L) x) :=
    nativeD5OriginalOldSameUExtReflected_inclusion_sectionInjective K U c closed L
  exact ⟨R.frameViaSectionSplitting P s q hi natural, R.frameViaSectionSplitting_isFree P s q hi natural⟩

#print axioms nativeD5OriginalOldSameUExtReflected_middleFrame
end HigherReconstruction.D5ActualAffine
end
