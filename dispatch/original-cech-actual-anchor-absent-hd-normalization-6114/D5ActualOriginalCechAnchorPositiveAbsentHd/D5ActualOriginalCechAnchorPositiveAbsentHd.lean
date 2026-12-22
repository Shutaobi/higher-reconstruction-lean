import D5ActualOriginalCechInsertedDifferentialPartition

/-! At an absent-anchor support, the actual Hd term is the
diagonal coordinate plus its individually lifted off-anchor
summands. This uses the actual section differential partition
and does not cancel any of the other summands. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
open scoped BigOperators
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules) (V : (literalSixChartScheme K).Opens)
variable (a : Fin 6) (h : V ≤ nativeD5OriginalSixOrderedAtlas K a)

theorem nativeD5OriginalCechAnchor_positive_absent_Hd
    {n : ℕ} (s : Intersection 6 (n + 1)) (ha : a ∉ s.val)
    (c : NativeD5OriginalCechSectionSlots K T V (n + 1)) :
    let t := nativeD5OriginalCechAnchorInsertIndex a s ha
    let Out := chartSections V (nativeD5OriginalCechCoefficientSheaf K T s.val)
    let Big := chartSections V (nativeD5OriginalCechCoefficientSheaf K T t.val)
    let E : Out ≃ₗ[chartRing V] Big := nativeD5OriginalCechAnchorFaceSectionEquiv K T V a h s.val
    let L : Big →ₗ[chartRing V] Out := sign t.val a • E.symm.toLinearMap
    let g (b : Face s.val) : Big := sign t.val b.val •
      (nativeD5OriginalCechCoefficientFace K T (Finset.erase_subset b.val t.val)).val.app (op V)
        (c (face t (nativeD5OriginalCechInsertedOtherFace a s ha b)))
    nativeD5OriginalCechAnchorH_positive K T V a h (n + 1)
        (nativeD5OriginalCechSectionDifferential K T V (n + 1) c) s =
      c s + ∑ b, L (g b) := by
  let t := nativeD5OriginalCechAnchorInsertIndex a s ha
  let Out := chartSections V (nativeD5OriginalCechCoefficientSheaf K T s.val)
  let Big := chartSections V (nativeD5OriginalCechCoefficientSheaf K T t.val)
  let E : Out ≃ₗ[chartRing V] Big := nativeD5OriginalCechAnchorFaceSectionEquiv K T V a h s.val
  let α := sign t.val a
  let L : Big →ₗ[chartRing V] Out := α • E.symm.toLinearMap
  let g (b : Face s.val) : Big := sign t.val b.val •
    (nativeD5OriginalCechCoefficientFace K T (Finset.erase_subset b.val t.val)).val.app (op V)
      (c (face t (nativeD5OriginalCechInsertedOtherFace a s ha b)))
  let d := nativeD5OriginalCechSectionDifferential K T V (n + 1) c
  have diff : d t = (α • E (c s) : Big) + ∑ b, g b :=
    nativeD5OriginalCechInsertedSectionDifferential_partition K T V c s a ha
  have read : nativeD5OriginalCechAnchorH_positive K T V a h (n + 1) d s = L (d t) :=
    nativeD5OriginalCechAnchorH_positive_apply_absent K T V a h (n + 1) d s ha
  have diag : L (α • E (c s)) = c s := by
    have square : α * α = 1 := nativeActualCechSign_mul_self t.val a
    change (α • E.symm (α • E (c s)) : Out) = c s
    rw [map_zsmul, LinearEquiv.symm_apply_apply, smul_smul, square, one_zsmul]
  calc
    _ = L (d t) := read
    _ = L ((α • E (c s) : Big) + ∑ b, g b) := congrArg (fun z : Big => L z) diff
    _ = L (α • E (c s)) + ∑ b, L (g b) := by rw [map_add, map_sum]
    _ = _ := congrArg (fun z : Out => z + ∑ b, L (g b)) diag

#print axioms nativeD5OriginalCechAnchor_positive_absent_Hd
end HigherReconstruction.D5ActualAffine
end
