import D5ActualOriginalCechAnchorPresentDistinguishedFace
import D5ActualOriginalCechSectionDifferential

/-! The fixed-open positive-degree identity at an output support
containing the anchor. The actual H vanishes on that support;
in dH precisely its distinguished face remains. This statement
is local and does not assert the other branch. -/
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

theorem nativeD5OriginalCechAnchor_positive_present
    {n : ℕ} (s : Intersection 6 (n + 1)) (ha : a ∈ s.val)
    (c : NativeD5OriginalCechSectionSlots K T V (n + 1)) :
    let Out := chartSections V (nativeD5OriginalCechCoefficientSheaf K T s.val)
    let L : Out := nativeD5OriginalCechSectionDifferential K T V n
      (nativeD5OriginalCechAnchorH_positive K T V a h n c) s
    let R : Out := nativeD5OriginalCechAnchorH_positive K T V a h (n + 1)
      (nativeD5OriginalCechSectionDifferential K T V (n + 1) c) s
    L + R = c s := by
  let ia := nativeD5OriginalCechPresentAnchorFace a s ha
  let Out := chartSections V (nativeD5OriginalCechCoefficientSheaf K T s.val)
  let H := nativeD5OriginalCechAnchorH_positive K T V a h n c
  let g (b : Face s.val) : Out := sign s.val b.val •
    (nativeD5OriginalCechCoefficientFace K T (Finset.erase_subset b.val s.val)).val.app (op V) (H (face s b))
  have off (b : Face s.val) (hb : b ≠ ia) : g b = (0 : Out) := by
    have distinct : a ≠ b.val := by
      intro e
      exact hb (Subtype.ext e.symm)
    have stays : a ∈ (face s b).val :=
      ((nativeActualCechAnchor_present_support s.val a ha).2 b).mpr distinct
    let In := chartSections V (nativeD5OriginalCechCoefficientSheaf K T (face s b).val)
    let f : In →ₗ[chartRing V] Out :=
      ((nativeD5OriginalCechCoefficientFace K T (Finset.erase_subset b.val s.val)).val.app (op V)).hom
    have vanish : H (face s b) = (0 : In) :=
      nativeD5OriginalCechAnchorH_positive_apply_present K T V a h n c (face s b) stays
    have read : g b = (sign s.val b.val • f (H (face s b)) : Out) := rfl
    rw [read, vanish, map_zero, smul_zero]
  have sumEq : (∑ b : Face s.val, g b) = g ia := by
    classical
    exact Finset.sum_eq_single ia (fun b _ hb => off b hb)
      (fun hn => (hn (Finset.mem_univ ia)).elim)
  have dH : nativeD5OriginalCechSectionDifferential K T V n H s = c s :=
    (nativeD5OriginalCechSectionDifferential_apply K T V n H s).trans
      (sumEq.trans (nativeD5OriginalCechAnchor_present_distinguishedFace K T V a h s ha c))
  have Hd : nativeD5OriginalCechAnchorH_positive K T V a h (n + 1)
      (nativeD5OriginalCechSectionDifferential K T V (n + 1) c) s = (0 : Out) :=
    nativeD5OriginalCechAnchorH_positive_apply_present K T V a h (n + 1)
      (nativeD5OriginalCechSectionDifferential K T V (n + 1) c) s ha
  exact (congrArg₂ (fun x y : Out => x + y) dH Hd).trans (add_zero (c s))

#print axioms nativeD5OriginalCechAnchor_positive_present
end HigherReconstruction.D5ActualAffine
end
