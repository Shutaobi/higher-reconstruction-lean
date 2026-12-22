import D5ActualOriginalOldSameUExtReflectedSectionRead
import D5ActualOriginalSameUExtOrderedOverlapTransition

/-! The same unipotent transition on the literal old inverse
pair. The old first coordinates are the actual native reads
through the fixed counit; the input to the cocycle is the
literal old reflected q, not an independently supplied arrow. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement
universe u

variable (K : Type u) [Field K] [CharZero K] (U : (independentOldRawScheme K).Modules)
local notation "T₀" =>
  NativeD5NamedOldGraphInput.nativeChosenBundle (nativeD5IndependentOldActualGraphInput K) U

theorem nativeD5OriginalOldSameUExtReflected_orderedOverlapTransition
    (c : NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T₀) ⊤ 1)
    (closed : nativeD5OriginalEndSheafTopDifferential K T₀ 1 c = 0)
    (a b : Fin 6) (hab : a < b) (V : (literalSixChartScheme K).Opens)
    (h : V ≤ nativeD5OriginalCechWindow K ⊤ (nativeD5OriginalCechOrderedSingletonPair a b hab).val)
    (w : chartSections (nativeD5OriginalOldOpenOfNative K V)
      (nativeD5OriginalOldSameUExtOrdinaryReflected K U c closed).middle) :
    let W := nativeD5OriginalOldOpenOfNative K V
    let S := nativeD5OriginalOldSameUExtOrdinaryReflected K U c closed
    let s := nativeD5OriginalCechOrderedSingletonPair a b hab
    let hv := nativeD5OriginalCechOrderedSingletonPair_inside K a b hab V h
    let z := nativeD5OriginalOldSameUExtReflectedSectionRead K U c closed V w
    let rₐ : chartSections W U := nativeD5OriginalSameUExtAnchorInclusionRetract K T₀ c V a hv.1 z
    let rᵦ : chartSections W U := nativeD5OriginalSameUExtAnchorInclusionRetract K T₀ c V b hv.2 z
    let y := S.quotient.val.app (op W) w
    let f : chartSections W U :=
      nativeActualMeetInsideEndRead (nativeD5OriginalCechWindow K ⊤ s.val) V h T₀ (c s) y
    rᵦ = rₐ + f := by
  let W := nativeD5OriginalOldOpenOfNative K V
  let S := nativeD5OriginalOldSameUExtOrdinaryReflected K U c closed
  let s := nativeD5OriginalCechOrderedSingletonPair a b hab
  let hv := nativeD5OriginalCechOrderedSingletonPair_inside K a b hab V h
  let z := nativeD5OriginalOldSameUExtReflectedSectionRead K U c closed V w
  let A := chartSections V T₀
  let rₐ : A := nativeD5OriginalSameUExtAnchorInclusionRetract K T₀ c V a hv.1 z
  let rᵦ : A := nativeD5OriginalSameUExtAnchorInclusionRetract K T₀ c V b hv.2 z
  let y : A := S.quotient.val.app (op W) w
  let qz : A := (nativeD5OriginalSameUExtQuotient K T₀ c).val.app (op V) z
  let C := nativeActualMeetInsideEndRead (nativeD5OriginalCechWindow K ⊤ s.val) V h T₀ (c s)
  have read : y = qz := nativeD5OriginalOldSameUExtReflected_quotient_sectionRead K U c closed V w
  change rᵦ = rₐ + C y
  calc
    rᵦ = rₐ + C qz := nativeD5OriginalSameUExt_orderedOverlapTransition K T₀ c a b hab V h z
    _ = rₐ + C y := congrArg (fun x : A => rₐ + C x) read.symm

#print axioms nativeD5OriginalOldSameUExtReflected_orderedOverlapTransition
end HigherReconstruction.D5ActualAffine
end
