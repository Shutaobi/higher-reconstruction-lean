import D5ActualOriginalOldSameUOrderedTopFaceRestriction
import D5ActualOriginalOldSameUOrderedTopSlotsAddEquiv
import D5ActualOriginalCechSectionDifferential

/-! Under the same original scheme isomorphisms the literal old U
signed restriction sum is conjugate to the existing ordered Fin6
differential of T₀. This is an ordinary additive cochain statement. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement
open scoped BigOperators
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (U : (independentOldRawScheme K).Modules)

def nativeD5OriginalOldSameUOrderedDifferential (n : ℕ)
    (x : NativeD5OriginalOldSameUOrderedSlots K U n) :
    NativeD5OriginalOldSameUOrderedSlots K U (n + 1) :=
  fun s => ∑ i : Face s.val, (sign s.val i.val •
    nativeActualSectionsRestriction
      (nativeAtlasFiniteIntersection (nativeD5OriginalOldSameUOrderedSixCover K) (s.val.erase i.val))
      (nativeAtlasFiniteIntersection (nativeD5OriginalOldSameUOrderedSixCover K) s.val)
      (nativeAtlasFiniteIntersection_subset (nativeD5OriginalOldSameUOrderedSixCover K)
        (Finset.erase_subset i.val s.val)) U (x (face s i)) :
    chartSections (nativeAtlasFiniteIntersection (nativeD5OriginalOldSameUOrderedSixCover K) s.val) U)

theorem nativeD5OriginalOldSameUOrderedTopSlots_differential (n : ℕ)
    (x : NativeD5OriginalCechSectionSlots K ((nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U) ⊤ n) :
    nativeD5OriginalOldSameUOrderedTopSlotsAddEquiv K U (n + 1)
      (nativeD5OriginalCechSectionDifferential K
        ((nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U) ⊤ n x) =
      nativeD5OriginalOldSameUOrderedDifferential K U n
        (nativeD5OriginalOldSameUOrderedTopSlotsAddEquiv K U n x) := by
  funext s
  rw [nativeD5OriginalOldSameUOrderedTopSlotsAddEquiv_apply,
    nativeD5OriginalCechSectionDifferential_apply_actualWindow, map_sum]
  unfold nativeD5OriginalOldSameUOrderedDifferential
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul, nativeD5OriginalOldSameUOrderedTopSlotsAddEquiv_apply]
  exact congrArg
    (fun y : chartSections
      (nativeAtlasFiniteIntersection (nativeD5OriginalOldSameUOrderedSixCover K) s.val) U =>
        sign s.val i.val • y)
    (nativeD5OriginalOldSameUOrderedTopFaceAddEquiv_restrict K U
      (Finset.erase_subset i.val s.val) (x (face s i)))

#print axioms nativeD5OriginalOldSameUOrderedDifferential
#print axioms nativeD5OriginalOldSameUOrderedTopSlots_differential
end HigherReconstruction.D5ActualAffine
end
