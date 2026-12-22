import D5ActualOriginalCechAnchorPositiveAbsentHd
import D5ActualOriginalCechAnchorCrossCochainCancel

/-! Fixed-open positive degree, absent-anchor branch. The
actual dH and Hd terms are paired by the same exact dependent
face index and cancel, except for the Hd diagonal c(s). -/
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

theorem nativeD5OriginalCechAnchor_positive_absent
    {n : ℕ} (s : Intersection 6 (n + 1)) (ha : a ∉ s.val)
    (c : NativeD5OriginalCechSectionSlots K T V (n + 1)) :
    let Out := chartSections V (nativeD5OriginalCechCoefficientSheaf K T s.val)
    let L : Out := nativeD5OriginalCechSectionDifferential K T V n
      (nativeD5OriginalCechAnchorH_positive K T V a h n c) s
    let R : Out := nativeD5OriginalCechAnchorH_positive K T V a h (n + 1)
      (nativeD5OriginalCechSectionDifferential K T V (n + 1) c) s
    L + R = c s := by
  let t := nativeD5OriginalCechAnchorInsertIndex a s ha
  let Out := chartSections V (nativeD5OriginalCechCoefficientSheaf K T s.val)
  let Big := chartSections V (nativeD5OriginalCechCoefficientSheaf K T t.val)
  let E : Out ≃ₗ[chartRing V] Big := nativeD5OriginalCechAnchorFaceSectionEquiv K T V a h s.val
  let L : Big →ₗ[chartRing V] Out := sign t.val a • E.symm.toLinearMap
  let x : Out := c s
  let H := nativeD5OriginalCechAnchorH_positive K T V a h n c
  let dTerm (b : Face s.val) : Out := sign s.val b.val •
    (nativeD5OriginalCechCoefficientFace K T (Finset.erase_subset b.val s.val)).val.app (op V) (H (face s b))
  let hTerm (b : Face s.val) : Out := L (sign t.val b.val •
    (nativeD5OriginalCechCoefficientFace K T (Finset.erase_subset b.val t.val)).val.app (op V)
      (c (face t (nativeD5OriginalCechInsertedOtherFace a s ha b))))
  have dH : nativeD5OriginalCechSectionDifferential K T V n H s = ∑ b, dTerm b :=
    nativeD5OriginalCechSectionDifferential_apply K T V n H s
  have Hd : nativeD5OriginalCechAnchorH_positive K T V a h (n + 1)
      (nativeD5OriginalCechSectionDifferential K T V (n + 1) c) s = x + ∑ b, hTerm b :=
    nativeD5OriginalCechAnchor_positive_absent_Hd K T V a h s ha c
  have pair (b : Face s.val) : hTerm b + dTerm b = (0 : Out) :=
    nativeD5OriginalCechAnchor_crossCochain_pairCancel K T V a h s ha b c
  have off : (∑ b, hTerm b) + (∑ b, dTerm b) = (0 : Out) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro b _
    exact pair b
  have join : (∑ b, dTerm b) + (x + ∑ b, hTerm b) = x := by
    calc
      _ = x + ((∑ b, hTerm b) + (∑ b, dTerm b)) := by ac_rfl
      _ = _ := by rw [off, add_zero]
  exact (congrArg₂ (fun l r : Out => l + r) dH Hd).trans join

#print axioms nativeD5OriginalCechAnchor_positive_absent
end HigherReconstruction.D5ActualAffine
end
