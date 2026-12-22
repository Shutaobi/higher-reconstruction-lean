import D5ActualOriginalOldSameUExtReflectedAnchoredQuotient

/-! Read the literal old reflected middle on an old inverse open
through the actual counit at the same native twisted kernel.
The second coordinate is the original reflected q evaluated on
that same old open. There is no new isomorphism of extensions. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement
universe u

variable (K : Type u) [Field K] [CharZero K] (U : (independentOldRawScheme K).Modules)
local notation "T₀" =>
  NativeD5NamedOldGraphInput.nativeChosenBundle (nativeD5IndependentOldActualGraphInput K) U

def nativeD5OriginalOldSameUExtReflectedSectionRead
    (c : NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T₀) ⊤ 1)
    (closed : nativeD5OriginalEndSheafTopDifferential K T₀ 1 c = 0)
    (V : (literalSixChartScheme K).Opens) :
    chartSections (nativeD5OriginalOldOpenOfNative K V)
      (nativeD5OriginalOldSameUExtOrdinaryReflected K U c closed).middle →
      chartSections V (nativeD5OriginalSameUExtTwistedKernel K T₀ c) := by
  let S := nativeD5OriginalSameUExtOrdinaryExactSequence K T₀ c closed
  let e := nativeD5OriginalOldSameUBundleEquivalence K
  let M := e.inverse.obj S.middle
  let ψ : e.functor.obj M ≅ S.middle := e.counitIso.app S.middle
  exact fun x => ψ.hom.val.app (op V) x

theorem nativeD5OriginalOldSameUExtReflected_quotient_sectionRead
    (c : NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T₀) ⊤ 1)
    (closed : nativeD5OriginalEndSheafTopDifferential K T₀ 1 c = 0)
    (V : (literalSixChartScheme K).Opens)
    (x : chartSections (nativeD5OriginalOldOpenOfNative K V)
      (nativeD5OriginalOldSameUExtOrdinaryReflected K U c closed).middle) :
    let W := nativeD5OriginalOldOpenOfNative K V
    let R := nativeD5OriginalOldSameUExtOrdinaryReflected K U c closed
    (R.quotient.val.app (op W) x : chartSections V T₀) =
      (nativeD5OriginalSameUExtQuotient K T₀ c).val.app (op V)
        (nativeD5OriginalOldSameUExtReflectedSectionRead K U c closed V x) := by
  let S := nativeD5OriginalSameUExtOrdinaryExactSequence K T₀ c closed
  let e := nativeD5OriginalOldSameUBundleEquivalence K
  let F := e.functor
  let M := e.inverse.obj S.middle
  let ψ : F.obj M ≅ S.middle := e.counitIso.app S.middle
  let q := NativeActualModuleSelfExtension.inverseQuotient F S ψ
  have h : F.map q = ψ.hom ≫ S.quotient :=
    NativeActualModuleSelfExtension.inverseQuotient_map F S ψ
  exact (nativeD5OriginalOldTransport_map_sections K q V x).symm.trans
    (congrArg (fun g : F.obj M ⟶ F.obj U => g.val.app (op V) x) h)

#print axioms nativeD5OriginalOldSameUExtReflectedSectionRead
#print axioms nativeD5OriginalOldSameUExtReflected_quotient_sectionRead
end HigherReconstruction.D5ActualAffine
end
