import D5ActualOriginalOldSameUExtSplitTransport
import D5ActualOriginalSameUExtOrdinaryExactSequence
import D5ActualOriginalOldTransportQuotientSections
import D5ActualOriginalSameUExtAnchoredQuotientSections

/-! The actual ordinary old extension reflected from the very
same closed c, without using any named global split. On the
old open corresponding to an anchored native open, its literal
quotient has the transmitted section lifts. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (U : (independentOldRawScheme K).Modules)
local notation "T₀" =>
  NativeD5NamedOldGraphInput.nativeChosenBundle (nativeD5IndependentOldActualGraphInput K) U

def nativeD5OriginalOldSameUExtOrdinaryReflected
    (c : NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T₀) ⊤ 1)
    (closed : nativeD5OriginalEndSheafTopDifferential K T₀ 1 c = 0) : NativeActualModuleSelfExtension U := by
  let e := nativeD5OriginalOldSameUBundleEquivalence K
  let F := e.functor
  let S := nativeD5OriginalSameUExtOrdinaryExactSequence K T₀ c closed
  let w : F.obj (e.inverse.obj S.middle) ≅ S.middle := e.counitIso.app S.middle
  exact NativeActualModuleSelfExtension.inverseExtension F S w
    (nativeD5OriginalOldSameUBundleEquivalence_map_zero K)

theorem nativeD5OriginalOldSameUExtReflected_anchoredQuotientSurjective
    (c : NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T₀) ⊤ 1)
    (closed : nativeD5OriginalEndSheafTopDifferential K T₀ 1 c = 0)
    (V : (literalSixChartScheme K).Opens)
    (a : Fin 6) (ha : V ≤ nativeD5OriginalSixOrderedAtlas K a) :
    let R := nativeD5OriginalOldSameUExtOrdinaryReflected K U c closed
    let W := nativeD5OriginalOldOpenOfNative K V
    Function.Surjective (fun x : chartSections W R.middle => R.quotient.val.app (op W) x) := by
  let e := nativeD5OriginalOldSameUBundleEquivalence K
  let F := e.functor
  let S := nativeD5OriginalSameUExtOrdinaryExactSequence K T₀ c closed
  let M := e.inverse.obj S.middle
  let w : F.obj M ≅ S.middle := e.counitIso.app S.middle
  let q := NativeActualModuleSelfExtension.inverseQuotient F S w
  let W := nativeD5OriginalOldOpenOfNative K V
  change Function.Surjective (fun x : chartSections W M => q.val.app (op W) x)
  exact nativeD5OriginalOldTransport_quotient_sectionSurjective K q w S.quotient
    (NativeActualModuleSelfExtension.inverseQuotient_map F S w) V
    (nativeD5OriginalSameUExtQuotient_anchored_sectionSurjective K T₀ c closed V a ha)

#print axioms nativeD5OriginalOldSameUExtOrdinaryReflected
#print axioms nativeD5OriginalOldSameUExtReflected_anchoredQuotientSurjective
end HigherReconstruction.D5ActualAffine
end
