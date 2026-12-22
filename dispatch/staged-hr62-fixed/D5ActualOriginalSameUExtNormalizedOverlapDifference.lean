import D5ActualOriginalSameUExtAnchorNormalizedSection
import D5ActualOriginalSameUExtOrderedOverlapTransition

/-! The same local quotient sections produce the negative of the
literal cocycle under the usual b-minus-a Čech convention.
The difference uses the actual inclusion, not an abstract
extension class or a supplied boundary. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)
variable (c : NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T) ⊤ 1)

theorem nativeD5OriginalSameUExt_normalizedOverlapDifference
    (closed : nativeD5OriginalEndSheafTopDifferential K T 1 c = 0)
    (a b : Fin 6) (hab : a < b) (V : (literalSixChartScheme K).Opens)
    (h : V ≤ nativeD5OriginalCechWindow K ⊤ (nativeD5OriginalCechOrderedSingletonPair a b hab).val)
    (y : chartSections V T) :
    let s := nativeD5OriginalCechOrderedSingletonPair a b hab
    let hv := nativeD5OriginalCechOrderedSingletonPair_inside K a b hab V h
    let E := nativeD5OriginalSameUExtTwistedKernel K T c
    let zₐ : chartSections V E := nativeD5OriginalSameUExtAnchorNormalizedSection K T c V a hv.1 closed y
    let zᵦ : chartSections V E := nativeD5OriginalSameUExtAnchorNormalizedSection K T c V b hv.2 closed y
    let k : chartSections V T :=
      nativeActualMeetInsideEndRead (nativeD5OriginalCechWindow K ⊤ s.val) V h T (c s) y
    zᵦ - zₐ = (nativeD5OriginalSameUExtInclusion K T c).val.app (op V) (-k) := by
  let s := nativeD5OriginalCechOrderedSingletonPair a b hab
  let hv := nativeD5OriginalCechOrderedSingletonPair_inside K a b hab V h
  let E := nativeD5OriginalSameUExtTwistedKernel K T c
  let A := chartSections V T
  let B := chartSections V E
  let R := chartRing V
  let rₐ : B →ₗ[R] A := nativeD5OriginalSameUExtAnchorInclusionRetract K T c V a hv.1
  let rᵦ : B →ₗ[R] A := nativeD5OriginalSameUExtAnchorInclusionRetract K T c V b hv.2
  let zₐ : B := nativeD5OriginalSameUExtAnchorNormalizedSection K T c V a hv.1 closed y
  let zᵦ : B := nativeD5OriginalSameUExtAnchorNormalizedSection K T c V b hv.2 closed y
  let C := nativeActualMeetInsideEndRead (nativeD5OriginalCechWindow K ⊤ s.val) V h T (c s)
  let i : A →ₗ[R] B := ((nativeD5OriginalSameUExtInclusion K T c).val.app (op V)).hom
  let q : B →ₗ[R] A := ((nativeD5OriginalSameUExtQuotient K T c).val.app (op V)).hom
  have ha : rₐ zₐ = 0 ∧ q zₐ = y :=
    nativeD5OriginalSameUExtAnchorNormalizedSection_reads K T c V a hv.1 closed y
  have hb : rᵦ zᵦ = 0 ∧ q zᵦ = y :=
    nativeD5OriginalSameUExtAnchorNormalizedSection_reads K T c V b hv.2 closed y
  have htr : rᵦ zₐ = rₐ zₐ + C (q zₐ) :=
    nativeD5OriginalSameUExt_orderedOverlapTransition K T c a b hab V h zₐ
  have hba : rᵦ zₐ = C y := by rw [htr, ha.1, ha.2, zero_add]
  have hz : q (zᵦ - zₐ) = 0 := by rw [map_sub, hb.2, ha.2, sub_self]
  let S := nativeD5OriginalSameUExtOrdinaryExactSequence K T c closed
  have hk : q (zᵦ - zₐ) = 0 ↔ ∃ x : A, i x = zᵦ - zₐ :=
    NativeActualModuleSelfExtension.section_kernel_iff S (op V) (zᵦ - zₐ)
  obtain ⟨x, hx⟩ := hk.mp hz
  have hR : rᵦ (zᵦ - zₐ) = -C y := by rw [map_sub, hb.1, hba, zero_sub]
  have hi : rᵦ (i x) = x :=
    nativeD5OriginalSameUExtAnchorInclusionRetract_inclusion K T c V b hv.2 x
  have hx' : x = -C y := hi.symm.trans ((congrArg (fun z : B => rᵦ z) hx).trans hR)
  exact hx.symm.trans (congrArg (fun z : A => i z) hx')

#print axioms nativeD5OriginalSameUExt_normalizedOverlapDifference
end HigherReconstruction.D5ActualAffine
end
