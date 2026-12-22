import D5ActualOriginalCechCoefficientStacksOrderedFace
import D5ActualOriginalEndSheafTopStacksPositions

/-! The original coefficient's signed differential is the increasing
tuple restriction sum on the actual Fin6 cover. This also applies to
the actual evaluation kernel, which need not be an End sheaf. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
open scoped BigOperators
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (E : (literalSixChartScheme K).Modules)

def nativeD5OriginalCechCoefficientOrderedDifferential (n : ℕ)
    (c : NativeD5OriginalCechCoefficientOrderedSlots K E n) :
    NativeD5OriginalCechCoefficientOrderedSlots K E (n + 1) :=
  fun t => ∑ j : Fin ((n + 1) + 1), (((-1 : ℤ) ^ (j : ℕ)) •
    E.val.map (nativeD5OriginalCechTupleDrop K t j).op
      (c ((Fin.succAboveOrderEmb j).trans t)) :
      chartSections (nativeD5OriginalCechTupleOpen K t) E)

private theorem nativeD5OriginalCechCoefficient_stacksPositions
    (n : ℕ) (c : NativeD5OriginalCechSectionSlots K E ⊤ n)
    (s : Intersection 6 (n + 1)) :
    nativeD5OriginalCechStacksPositionIdentity K E n c s := by
  unfold nativeD5OriginalCechStacksPositionIdentity
  let f (i : Face s.val) : chartSections (nativeD5OriginalCechWindow K ⊤ s.val) E :=
    sign s.val i.val • E.val.map
      (nativeD5OriginalCechWindow_restriction K ⊤ (Finset.erase_subset i.val s.val)).op
      (c (face s i))
  calc
    _ = ∑ i : Face s.val, f i :=
      nativeD5OriginalCechSectionDifferential_apply_actualWindow K E ⊤ n c s
    _ = ∑ j : Fin ((n + 1) + 1), f (nativeCechStacksFace s j) :=
      (Equiv.sum_comp (nativeCechStacksFace s).toEquiv f).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [f]
      rw [nativeCechStacksOrderedIndex_sign s j]

theorem nativeD5OriginalCechCoefficientOrderedDifferential_compare (n : ℕ)
    (c : NativeD5OriginalCechSectionSlots K E ⊤ n) :
    nativeD5OriginalCechCoefficientOrderedAddEquiv K E (n + 1)
      (nativeD5OriginalCechSectionDifferential K E ⊤ n c) =
      nativeD5OriginalCechCoefficientOrderedDifferential K E n
        (nativeD5OriginalCechCoefficientOrderedAddEquiv K E n c) := by
  funext t
  obtain ⟨s, rfl⟩ := (nativeCechStacksOrderedIndex 6 (n + 1)).surjective t
  rw [nativeD5OriginalCechCoefficientOrderedAddEquiv_read]
  have hs := nativeD5OriginalCechCoefficient_stacksPositions K E n c s
  unfold nativeD5OriginalCechStacksPositionIdentity at hs
  rw [hs, map_sum]
  unfold nativeD5OriginalCechCoefficientOrderedDifferential
  apply Finset.sum_congr rfl
  intro j _
  rw [map_zsmul]
  exact congrArg
    (fun x : chartSections (nativeD5OriginalCechTupleOpen K (nativeCechStacksOrderedIndex 6 (n + 1) s)) E =>
      ((-1 : ℤ) ^ (j : ℕ)) • x)
    (nativeD5OriginalCechCoefficientOrdered_addCast_restriction K E n c s j)

#print axioms nativeD5OriginalCechCoefficientOrderedDifferential
#print axioms nativeD5OriginalCechCoefficientOrderedDifferential_compare
end HigherReconstruction.D5ActualAffine
end
