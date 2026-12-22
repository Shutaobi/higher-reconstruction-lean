import D5ActualOriginalCechAnchorHPositive
import D5ActualOriginalCechAnchorPresentDiagonal

/-! In positive degree at a support containing the anchor, the
actual dH contribution at its distinguished face is the original
cochain coordinate. The reinserted **typed** index is exactly the
given support. No claim about the other summands is made here. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

def nativeD5OriginalCechPresentAnchorFace {n : ℕ}
    (a : Fin 6) (s : Intersection 6 (n + 1)) (ha : a ∈ s.val) : Face s.val :=
  ⟨a, ha⟩

theorem nativeD5OriginalCechPresentAnchorFace_absent {n : ℕ}
    (a : Fin 6) (s : Intersection 6 (n + 1)) (ha : a ∈ s.val) :
    a ∉ (face s (nativeD5OriginalCechPresentAnchorFace a s ha)).val := by
  change a ∉ s.val.erase a
  exact fun hm => (Finset.mem_erase.mp hm).1 rfl

theorem nativeD5OriginalCechPresentAnchorFace_reinsert {n : ℕ}
    (a : Fin 6) (s : Intersection 6 (n + 1)) (ha : a ∈ s.val) :
    nativeD5OriginalCechAnchorInsertIndex a (face s (nativeD5OriginalCechPresentAnchorFace a s ha))
      (nativeD5OriginalCechPresentAnchorFace_absent a s ha) = s := by
  apply Subtype.ext
  exact (nativeActualCechAnchor_present_support s.val a ha).1

variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules) (V : (literalSixChartScheme K).Opens)
variable (a : Fin 6) (h : V ≤ nativeD5OriginalSixOrderedAtlas K a)

private theorem nativeD5OriginalCechSectionFace_insert_inverse_reindex
    {n : ℕ} (r : Intersection 6 n) (hr : a ∉ r.val) (s : Intersection 6 (n + 1))
    (e : nativeD5OriginalCechAnchorInsertIndex a r hr = s) (inc : r.val ⊆ s.val)
    (c : NativeD5OriginalCechSectionSlots K T V (n + 1)) :
    (nativeD5OriginalCechCoefficientFace K T inc).val.app (op V)
        ((nativeD5OriginalCechAnchorFaceSectionEquiv K T V a h r.val).symm
          (c (nativeD5OriginalCechAnchorInsertIndex a r hr))) = c s := by
  subst s
  exact (nativeD5OriginalCechAnchorFaceSectionEquiv K T V a h r.val).apply_symm_apply
    (c (nativeD5OriginalCechAnchorInsertIndex a r hr))

theorem nativeD5OriginalCechAnchor_present_distinguishedFace
    {n : ℕ} (s : Intersection 6 (n + 1)) (ha : a ∈ s.val)
    (c : NativeD5OriginalCechSectionSlots K T V (n + 1)) :
    (sign s.val a •
      (nativeD5OriginalCechCoefficientFace K T (Finset.erase_subset a s.val)).val.app (op V)
        (nativeD5OriginalCechAnchorH_positive K T V a h n c
          (face s (nativeD5OriginalCechPresentAnchorFace a s ha))) :
      chartSections V (nativeD5OriginalCechCoefficientSheaf K T s.val)) = c s := by
  let r := face s (nativeD5OriginalCechPresentAnchorFace a s ha)
  let hr := nativeD5OriginalCechPresentAnchorFace_absent a s ha
  let p := nativeD5OriginalCechAnchorInsertIndex a r hr
  let In := chartSections V (nativeD5OriginalCechCoefficientSheaf K T r.val)
  let Out := chartSections V (nativeD5OriginalCechCoefficientSheaf K T s.val)
  let L : In →ₗ[chartRing V] Out :=
    ((nativeD5OriginalCechCoefficientFace K T (Finset.erase_subset a s.val)).val.app (op V)).hom
  let z : In := (nativeD5OriginalCechAnchorFaceSectionEquiv K T V a h r.val).symm (c p)
  have sameIndex : p = s := nativeD5OriginalCechPresentAnchorFace_reinsert a s ha
  have sameSign : sign (insert a r.val) a = sign s.val a :=
    congrArg (fun j : Intersection 6 (n + 1) => sign j.val a) sameIndex
  have read : L z = c s := nativeD5OriginalCechSectionFace_insert_inverse_reindex K T V a h
    r hr s sameIndex (Finset.erase_subset a s.val) c
  have hread : nativeD5OriginalCechAnchorH_positive K T V a h n c r =
      (sign (insert a r.val) a • z : In) :=
    nativeD5OriginalCechAnchorH_positive_apply_absent K T V a h n c r hr
  have result : (sign s.val a • L (nativeD5OriginalCechAnchorH_positive K T V a h n c r) : Out) = c s := by
    rw [hread, map_zsmul, sameSign, smul_smul, nativeActualCechSign_mul_self, one_zsmul, read]
  exact result

#print axioms nativeD5OriginalCechPresentAnchorFace_absent
#print axioms nativeD5OriginalCechPresentAnchorFace_reinsert
#print axioms nativeD5OriginalCechAnchor_present_distinguishedFace
end HigherReconstruction.D5ActualAffine
end
