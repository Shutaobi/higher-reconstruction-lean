import D5ActualOriginalSameUExtAnchorCoordinates

/-! On an actual anchor, normalize the lift of a quotient section
by requiring the original first singleton coordinate to be zero.
This is the inverse of the chosen actual chart at (0,y), not an
assumption of a boundary or a global splitting. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)
variable (c : NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T) ⊤ 1)
variable (V : (literalSixChartScheme K).Opens)
variable (a : Fin 6) (ha : V ≤ nativeD5OriginalSixOrderedAtlas K a)
variable (closed : nativeD5OriginalEndSheafTopDifferential K T 1 c = 0)

def nativeD5OriginalSameUExtAnchorNormalizedSection :
    chartSections V T →ₗ[chartRing V]
      chartSections V (nativeD5OriginalSameUExtTwistedKernel K T c) :=
  (nativeD5OriginalSameUExtAnchorCoordinatesEquiv K T c V a ha closed).symm.toLinearMap.comp
    (LinearMap.inr (chartRing V) (chartSections V T) (chartSections V T))

theorem nativeD5OriginalSameUExtAnchorNormalizedSection_reads (y : chartSections V T) :
    let z := nativeD5OriginalSameUExtAnchorNormalizedSection K T c V a ha closed y
    nativeD5OriginalSameUExtAnchorInclusionRetract K T c V a ha z = 0 ∧
      (nativeD5OriginalSameUExtQuotient K T c).val.app (op V) z = y := by
  let A := chartSections V T
  let e := nativeD5OriginalSameUExtAnchorCoordinatesEquiv K T c V a ha closed
  let p : A × A := (0, y)
  let z := nativeD5OriginalSameUExtAnchorNormalizedSection K T c V a ha closed y
  have h : nativeD5OriginalSameUExtAnchorCoordinates K T c V a ha z = p :=
    e.apply_symm_apply p
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

#print axioms nativeD5OriginalSameUExtAnchorNormalizedSection
#print axioms nativeD5OriginalSameUExtAnchorNormalizedSection_reads
end HigherReconstruction.D5ActualAffine
end
