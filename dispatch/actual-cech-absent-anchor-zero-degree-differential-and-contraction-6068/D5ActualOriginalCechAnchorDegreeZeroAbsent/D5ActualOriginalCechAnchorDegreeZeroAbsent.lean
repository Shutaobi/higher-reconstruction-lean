import D5ActualOriginalCechDegreeZeroAbsentDifferential
import D5ActualOriginalCechAnchorAugmentedMinusOne

/-! The absent-anchor branch of the degree-zero identity on a fixed
original test open. This uses the actual original augmentation,
differential and H. The two-face calculation concerns degree zero
only and says nothing about global vanishing. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules) (V : (literalSixChartScheme K).Opens)
variable (a : Fin 6) (h : V ≤ nativeD5OriginalSixOrderedAtlas K a)

theorem nativeD5OriginalCechAnchor_degreeZero_absentBranch
    (c : NativeD5OriginalCechSectionSlots K T V 0) (s : Intersection 6 0) (ha : a ∉ s.val) :
    (nativeD5OriginalCechSectionAugmentation K T V (nativeD5OriginalCechAnchorH_zero K T V a h c) s :
      chartSections V (nativeD5OriginalCechCoefficientSheaf K T s.val)) +
      nativeD5OriginalCechAnchorH_positive K T V a h 0 (nativeD5OriginalCechSectionDifferential K T V 0 c) s =
      c s := by
  obtain ⟨b₀, hb⟩ := Finset.card_eq_one.mp (show s.val.card = 1 from s.property)
  let b : Face s.val := ⟨b₀, hb.symm ▸ Finset.mem_singleton_self b₀⟩
  let t := nativeD5OriginalCechAnchorInsertIndex a s ha
  let Out := chartSections V (nativeD5OriginalCechCoefficientSheaf K T s.val)
  let Big := chartSections V (nativeD5OriginalCechCoefficientSheaf K T t.val)
  let E : Out ≃ₗ[chartRing V] Big := nativeD5OriginalCechAnchorFaceSectionEquiv K T V a h s.val
  let x : Out := c s
  let z : Out := (nativeD5OriginalCechAugmentationLeg K T s.val).val.app
    (op V) (nativeD5OriginalCechAnchorH_zero K T V a h c)
  let α := sign t.val a
  let β := sign t.val b.val
  have weights : α + β = 0 := nativeD5OriginalCechDegreeZeroAbsent_signPair s a ha b
  have opposite : β = -α := by omega
  have squareSign : α * α = 1 := nativeActualCechSign_mul_self t.val a
  have crossSign : α * β = -1 := by rw [opposite, mul_neg, squareSign]
  have chartSquare :
      ((nativeD5OriginalCechCoefficientFace K T (nativeD5OriginalCechDegreeZero_anchor_subset s a)).val.app
        (op V) (c (nativeD5OriginalCechAnchorSingletonIndex a)) : Big) = E z :=
    (nativeD5OriginalCechDegreeZero_actualAugmentationSquare K T V a h s c).symm
  have differential :
      nativeD5OriginalCechSectionDifferential K T V 0 c t =
        (α • E x : Big) + (β • E z : Big) :=
    (nativeD5OriginalCechDegreeZeroAbsent_differentialPair K T V c s a ha b).trans
      (congrArg (fun y : Big => (α • E x : Big) + β • y) chartSquare)
  have Hd : nativeD5OriginalCechAnchorH_positive K T V a h 0
      (nativeD5OriginalCechSectionDifferential K T V 0 c) s = x + -z := by
    calc
      _ = α • E.symm (nativeD5OriginalCechSectionDifferential K T V 0 c t) :=
        nativeD5OriginalCechAnchorH_positive_apply_absent K T V a h 0
          (nativeD5OriginalCechSectionDifferential K T V 0 c) s ha
      _ = α • E.symm ((α • E x : Big) + (β • E z : Big)) :=
        congrArg (fun y : Big => α • E.symm y) differential
      _ = α • (α • x + β • z) := by
        simp only [map_add, map_zsmul, LinearEquiv.symm_apply_apply]
      _ = x + -z := by
        rw [smul_add, smul_smul, smul_smul, squareSign, crossSign, one_zsmul, neg_one_zsmul]
  have aug :
      nativeD5OriginalCechSectionAugmentation K T V (nativeD5OriginalCechAnchorH_zero K T V a h c) s = z :=
    nativeD5OriginalCechSectionAugmentation_apply K T V (nativeD5OriginalCechAnchorH_zero K T V a h c) s
  exact (congrArg₂ (fun y w : Out => y + w) aug Hd).trans (by
    calc
      z + (x + -z) = x + (z + -z) := by ac_rfl
      _ = x := by rw [add_neg_cancel, add_zero])

#print axioms nativeD5OriginalCechAnchor_degreeZero_absentBranch
end HigherReconstruction.D5ActualAffine
end
