import D5ActualOriginalCechDegreeZeroAbsentFaces
import D5ActualOriginalCechDegreeZeroActualAugmentationSquare
import D5ActualOriginalCechSectionDifferential

/-! The actual degree-zero differential at the two-label inserted
support, with both source slots read at their exact original indices.
No homotopy or cohomology conclusion is used here. -/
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

private theorem nativeD5OriginalCechDegreeZeroFace_reindex
    (c : NativeD5OriginalCechSectionSlots K T V 0) (t : Intersection 6 1) (i : Face t.val)
    (s : Intersection 6 0) (e : face t i = s) (inc : s.val ⊆ t.val) :
    (nativeD5OriginalCechCoefficientFace K T (Finset.erase_subset i.val t.val)).val.app
        (op V) (c (face t i)) =
      (nativeD5OriginalCechCoefficientFace K T inc).val.app (op V) (c s) := by
  subst s
  rfl

theorem nativeD5OriginalCechDegreeZeroAbsent_differentialPair
    (c : NativeD5OriginalCechSectionSlots K T V 0)
    (s : Intersection 6 0) (a : Fin 6) (ha : a ∉ s.val) (b : Face s.val) :
    let t := nativeD5OriginalCechAnchorInsertIndex a s ha
    let Out := chartSections V (nativeD5OriginalCechCoefficientSheaf K T t.val)
    let L : Out := (nativeD5OriginalCechCoefficientFace K T (Finset.subset_insert a s.val)).val.app (op V) (c s)
    let R : Out :=
      (nativeD5OriginalCechCoefficientFace K T (nativeD5OriginalCechDegreeZero_anchor_subset s a)).val.app
        (op V) (c (nativeD5OriginalCechAnchorSingletonIndex a))
    nativeD5OriginalCechSectionDifferential K T V 0 c t = (sign t.val a • L : Out) + (sign t.val b.val • R : Out) := by
  let t := nativeD5OriginalCechAnchorInsertIndex a s ha
  let ia := nativeD5OriginalCechDegreeZeroAbsent_anchorFace s a ha
  let ib := nativeD5OriginalCechDegreeZeroAbsent_otherFace s a ha b
  let Out := chartSections V (nativeD5OriginalCechCoefficientSheaf K T t.val)
  let g (i : Face t.val) : Out :=
    sign t.val i.val • (nativeD5OriginalCechCoefficientFace K T (Finset.erase_subset i.val t.val)).val.app
      (op V) (c (face t i))
  let L : Out := (nativeD5OriginalCechCoefficientFace K T (Finset.subset_insert a s.val)).val.app (op V) (c s)
  let R : Out :=
    (nativeD5OriginalCechCoefficientFace K T (nativeD5OriginalCechDegreeZero_anchor_subset s a)).val.app
      (op V) (c (nativeD5OriginalCechAnchorSingletonIndex a))
  have readA : g ia = (sign t.val a • L : Out) :=
    congrArg (fun z : Out => sign t.val a • z)
      (nativeD5OriginalCechDegreeZeroFace_reindex K T V c t ia s
        (nativeD5OriginalCechDegreeZeroAbsent_anchorFaceIndex s a ha) (Finset.subset_insert a s.val))
  have readB : g ib = (sign t.val b.val • R : Out) :=
    congrArg (fun z : Out => sign t.val b.val • z)
      (nativeD5OriginalCechDegreeZeroFace_reindex K T V c t ib (nativeD5OriginalCechAnchorSingletonIndex a)
        (nativeD5OriginalCechDegreeZeroAbsent_otherFaceIndex s a ha b)
        (nativeD5OriginalCechDegreeZero_anchor_subset s a))
  calc
    nativeD5OriginalCechSectionDifferential K T V 0 c t = ∑ i : Face t.val, g i :=
      nativeD5OriginalCechSectionDifferential_apply K T V 0 c t
    _ = g ia + g ib := nativeD5OriginalCechDegreeZeroAbsent_pair_sum s a ha b g
    _ = _ := congrArg₂ (fun x y : Out => x + y) readA readB

#print axioms nativeD5OriginalCechDegreeZeroAbsent_differentialPair
end HigherReconstruction.D5ActualAffine
end
