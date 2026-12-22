import D5ActualOriginalSameUExtOrderedOverlapDifferential
import D5ActualOriginalSameUExtActualOverlapTwistRead

/-! The two original anchor coordinates on their actual ordered
overlap are related by the unipotent shear prescribed by the
literal cocycle. The second coordinate is the very same q.
No replacement sheaf or global splitting is used. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

variable (K : Type u) [Field K] [CharZero K]

theorem nativeD5OriginalCechOrderedSingletonPair_inside
    (a b : Fin 6) (hab : a < b) (V : (literalSixChartScheme K).Opens)
    (h : V ≤ nativeD5OriginalCechWindow K ⊤ (nativeD5OriginalCechOrderedSingletonPair a b hab).val) :
    V ≤ nativeD5OriginalSixOrderedAtlas K a ∧ V ≤ nativeD5OriginalSixOrderedAtlas K b := by
  let t := nativeD5OriginalCechOrderedSingletonPair a b hab
  let U := nativeD5OriginalSixOrderedAtlas K
  have hv : V ≤ nativeAtlasFiniteIntersection U t.val := h.trans inf_le_right
  have ha : a ∈ t.val := Finset.mem_insert_self _ _
  have hb : b ∈ t.val := Finset.mem_insert.mpr (Or.inr (Finset.mem_insert_self _ _))
  exact ⟨hv.trans (nativeAtlasFiniteIntersection_le U ha),
    hv.trans (nativeAtlasFiniteIntersection_le U hb)⟩

variable (T : (literalSixChartScheme K).Modules)
variable (c : NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T) ⊤ 1)

theorem nativeD5OriginalSameUExt_orderedOverlapTransition
    (a b : Fin 6) (hab : a < b) (V : (literalSixChartScheme K).Opens)
    (h : V ≤ nativeD5OriginalCechWindow K ⊤ (nativeD5OriginalCechOrderedSingletonPair a b hab).val)
    (w : chartSections V (nativeD5OriginalSameUExtTwistedKernel K T c)) :
    let s := nativeD5OriginalCechOrderedSingletonPair a b hab
    let hv := nativeD5OriginalCechOrderedSingletonPair_inside K a b hab V h
    let rₐ : chartSections V T := nativeD5OriginalSameUExtAnchorInclusionRetract K T c V a hv.1 w
    let rᵦ : chartSections V T := nativeD5OriginalSameUExtAnchorInclusionRetract K T c V b hv.2 w
    let y := (nativeD5OriginalSameUExtQuotient K T c).val.app (op V) w
    rᵦ = rₐ + nativeActualMeetInsideEndRead (nativeD5OriginalCechWindow K ⊤ s.val) V h T (c s) y := by
  let s := nativeD5OriginalCechOrderedSingletonPair a b hab
  let Ω := nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) s.val
  let hv := nativeD5OriginalCechOrderedSingletonPair_inside K a b hab V h
  let A := chartSections V T
  let B := chartSections V (nativeD5OriginalCechCoefficientSheaf K T s.val)
  let rₐ : A := nativeD5OriginalSameUExtAnchorInclusionRetract K T c V a hv.1 w
  let rᵦ : A := nativeD5OriginalSameUExtAnchorInclusionRetract K T c V b hv.2 w
  let y : A := (nativeD5OriginalSameUExtQuotient K T c).val.app (op V) w
  let f : A := nativeActualMeetInsideEndRead (nativeD5OriginalCechWindow K ⊤ s.val) V h T (c s) y
  let x : NativeD5OriginalCechSectionSlots K T V 0 :=
    (nativeD5OriginalSameUExtTwistedKernel_fst K T c).val.app (op V) w
  let hΩ : V ≤ Ω := h.trans inf_le_right
  let e : A ≃ₗ[chartRing V] B := nativeActualMeetSectionsInsideEquiv Ω V hΩ T
  have e_read (z : A) :
      e z = (nativeD5OriginalCechAugmentationLeg K T s.val).val.app (op V) z :=
    (nativeActualMeetSectionsInsideEquiv_apply Ω V hΩ T z).trans
      (nativeD5OriginalCechAugmentationLeg_sections K T s.val V z).symm
  have h₁ : nativeD5OriginalCechSectionDifferential K T V 0 x s = e (rᵦ - rₐ) :=
    (nativeD5OriginalSameUExt_orderedOverlapDifferential K T c a b hab V hv.1 hv.2 w).trans
      (e_read (rᵦ - rₐ)).symm
  have h₂ : nativeD5OriginalCechSectionDifferential K T V 0 x s = e f :=
    (nativeD5OriginalSameUExt_actualOverlapTwistRead K T c s V h w).trans
      (nativeActualMeetSectionsInsideEquiv_apply Ω V hΩ T f).symm
  have hm : rᵦ - rₐ = f := e.injective (h₁.symm.trans h₂)
  change rᵦ = rₐ + f
  exact (sub_eq_iff_eq_add.mp hm).trans (add_comm f rₐ)

#print axioms nativeD5OriginalCechOrderedSingletonPair_inside
#print axioms nativeD5OriginalSameUExt_orderedOverlapTransition
end HigherReconstruction.D5ActualAffine
end
