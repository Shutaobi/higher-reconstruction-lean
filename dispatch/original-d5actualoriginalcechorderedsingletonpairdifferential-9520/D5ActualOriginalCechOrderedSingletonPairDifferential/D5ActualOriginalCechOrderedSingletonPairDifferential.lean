import D5ActualOriginalCechOrderedSingletonPair
import D5ActualOriginalCechDegreeZeroAbsentDifferential

/-! On the actual original increasing support a < b, the degree-zero
differential is the b-face minus the a-face. Both restrictions are
the original produced coefficient arrows, and both indices are
the actual literal singletons. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules) (V : (literalSixChartScheme K).Opens)

theorem nativeD5OriginalCechOrderedSingletonPair_differential
    (a b : Fin 6) (hab : a < b) (x : NativeD5OriginalCechSectionSlots K T V 0) :
    let sₐ := nativeD5OriginalCechAnchorSingletonIndex a
    let sᵦ := nativeD5OriginalCechAnchorSingletonIndex b
    let t := nativeD5OriginalCechOrderedSingletonPair a b hab
    let A := chartSections V (nativeD5OriginalCechCoefficientSheaf K T t.val)
    let L : A := (nativeD5OriginalCechCoefficientFace K T (Finset.subset_insert a sᵦ.val)).val.app
      (op V) (x sᵦ)
    let R : A := (nativeD5OriginalCechCoefficientFace K T
      (nativeD5OriginalCechDegreeZero_anchor_subset sᵦ a)).val.app (op V) (x sₐ)
    nativeD5OriginalCechSectionDifferential K T V 0 x t = L - R := by
  let sₐ := nativeD5OriginalCechAnchorSingletonIndex a
  let sᵦ := nativeD5OriginalCechAnchorSingletonIndex b
  let ha := nativeD5OriginalCechOrderedSingletonPair_notMem a b hab
  let t := nativeD5OriginalCechOrderedSingletonPair a b hab
  let j : Face sᵦ.val := ⟨b, Finset.mem_insert_self b (∅ : Finset (Fin 6))⟩
  let A := chartSections V (nativeD5OriginalCechCoefficientSheaf K T t.val)
  let L : A := (nativeD5OriginalCechCoefficientFace K T (Finset.subset_insert a sᵦ.val)).val.app
    (op V) (x sᵦ)
  let R : A := (nativeD5OriginalCechCoefficientFace K T
    (nativeD5OriginalCechDegreeZero_anchor_subset sᵦ a)).val.app (op V) (x sₐ)
  have signs := nativeD5OriginalCechOrderedSingletonPair_signs a b hab
  have h : nativeD5OriginalCechSectionDifferential K T V 0 x t =
      (sign t.val a • L : A) + (sign t.val b • R : A) :=
    nativeD5OriginalCechDegreeZeroAbsent_differentialPair K T V x sᵦ a ha j
  change nativeD5OriginalCechSectionDifferential K T V 0 x t = L - R
  calc
    _ = (sign t.val a • L : A) + (sign t.val b • R : A) := h
    _ = L - R := by
      rw [show sign t.val a = 1 from signs.1, show sign t.val b = -1 from signs.2,
        one_zsmul, neg_one_zsmul, sub_eq_add_neg]

#print axioms nativeD5OriginalCechOrderedSingletonPair_differential
end HigherReconstruction.D5ActualAffine
end
