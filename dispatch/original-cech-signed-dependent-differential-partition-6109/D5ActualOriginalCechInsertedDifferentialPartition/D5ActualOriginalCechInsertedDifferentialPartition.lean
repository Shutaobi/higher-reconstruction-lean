import D5ActualOriginalCechInsertedFaceSum
import D5ActualOriginalCechAnchorEraseInsertIndex
import D5ActualOriginalCechSectionDifferential

/-! Partition the actual signed differential at the inserted
support. Its distinguished face reads the original cochain at s;
all other terms read the literal dependent deleted-face slots.
There is no cancellation or cohomology assertion. -/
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

private theorem nativeD5OriginalCechSectionFace_reindex
    {n : ℕ} (c : NativeD5OriginalCechSectionSlots K T V n)
    (t : Intersection 6 (n + 1)) (i : Face t.val) (s : Intersection 6 n)
    (e : face t i = s) (inc : s.val ⊆ t.val) :
    (nativeD5OriginalCechCoefficientFace K T (Finset.erase_subset i.val t.val)).val.app
        (op V) (c (face t i)) =
      (nativeD5OriginalCechCoefficientFace K T inc).val.app (op V) (c s) := by
  subst s
  rfl

theorem nativeD5OriginalCechInsertedSectionDifferential_partition
    {n : ℕ} (c : NativeD5OriginalCechSectionSlots K T V n)
    (s : Intersection 6 n) (a : Fin 6) (ha : a ∉ s.val) :
    let t := nativeD5OriginalCechAnchorInsertIndex a s ha
    let Out := chartSections V (nativeD5OriginalCechCoefficientSheaf K T t.val)
    let L : Out :=
      (nativeD5OriginalCechCoefficientFace K T (Finset.subset_insert a s.val)).val.app (op V) (c s)
    let R (b : Face s.val) : Out := sign t.val b.val •
      (nativeD5OriginalCechCoefficientFace K T (Finset.erase_subset b.val t.val)).val.app (op V)
        (c (face t (nativeD5OriginalCechInsertedOtherFace a s ha b)))
    nativeD5OriginalCechSectionDifferential K T V n c t = (sign t.val a • L : Out) + ∑ b, R b := by
  let t := nativeD5OriginalCechAnchorInsertIndex a s ha
  let ia := nativeD5OriginalCechInsertedAnchorFace a s ha
  let Out := chartSections V (nativeD5OriginalCechCoefficientSheaf K T t.val)
  let g (i : Face t.val) : Out := sign t.val i.val •
    (nativeD5OriginalCechCoefficientFace K T (Finset.erase_subset i.val t.val)).val.app (op V)
      (c (face t i))
  let L : Out :=
    (nativeD5OriginalCechCoefficientFace K T (Finset.subset_insert a s.val)).val.app (op V) (c s)
  let R (b : Face s.val) : Out := g (nativeD5OriginalCechInsertedOtherFace a s ha b)
  have anchor : g ia = (sign t.val a • L : Out) :=
    congrArg (fun z : Out => sign t.val a • z)
      (nativeD5OriginalCechSectionFace_reindex K T V c t ia s
        (nativeD5OriginalCechInsertedAnchorFace_index a s ha) (Finset.subset_insert a s.val))
  have part : (∑ i : Face t.val, g i) = g ia + ∑ b : Face s.val, R b :=
    nativeD5OriginalCechInsertedFace_sum s.val a ha g
  calc
    nativeD5OriginalCechSectionDifferential K T V n c t = ∑ i : Face t.val, g i :=
      nativeD5OriginalCechSectionDifferential_apply K T V n c t
    _ = g ia + ∑ b : Face s.val, R b := part
    _ = _ := congrArg (fun z : Out => z + ∑ b : Face s.val, R b) anchor

#print axioms nativeD5OriginalCechInsertedSectionDifferential_partition
end HigherReconstruction.D5ActualAffine
end
