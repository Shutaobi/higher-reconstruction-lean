import D5ActualOriginalOldSameUOrderedTopFaceAddEquiv
import D5ActualOriginalCechAnchorHPositive

/-! The old-cover cochain slots of U and the native top slots of the
actual transported T₀ are identified on the same Fin6 supports. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (U : (independentOldRawScheme K).Modules)

abbrev NativeD5OriginalOldSameUOrderedSlots (n : ℕ) :=
  ∀ s : Intersection 6 n,
    chartSections (nativeAtlasFiniteIntersection (nativeD5OriginalOldSameUOrderedSixCover K) s.val) U

def nativeD5OriginalOldSameUOrderedTopSlotsAddEquiv (n : ℕ) :
    NativeD5OriginalCechSectionSlots K ((nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U) ⊤ n ≃+
      NativeD5OriginalOldSameUOrderedSlots K U n where
  toFun x s := nativeD5OriginalOldSameUOrderedTopFaceAddEquiv K U s.val (x s)
  invFun y s := (nativeD5OriginalOldSameUOrderedTopFaceAddEquiv K U s.val).symm (y s)
  left_inv x := funext fun s =>
    (nativeD5OriginalOldSameUOrderedTopFaceAddEquiv K U s.val).symm_apply_apply (x s)
  right_inv y := funext fun s =>
    (nativeD5OriginalOldSameUOrderedTopFaceAddEquiv K U s.val).apply_symm_apply (y s)
  map_add' x y := funext fun s =>
    (nativeD5OriginalOldSameUOrderedTopFaceAddEquiv K U s.val).map_add (x s) (y s)

theorem nativeD5OriginalOldSameUOrderedTopSlotsAddEquiv_apply (n : ℕ)
    (x : NativeD5OriginalCechSectionSlots K ((nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U) ⊤ n)
    (s : Intersection 6 n) :
    nativeD5OriginalOldSameUOrderedTopSlotsAddEquiv K U n x s =
      nativeD5OriginalOldSameUOrderedTopFaceAddEquiv K U s.val (x s) := rfl

#print axioms nativeD5OriginalOldSameUOrderedTopSlotsAddEquiv
#print axioms nativeD5OriginalOldSameUOrderedTopSlotsAddEquiv_apply
end HigherReconstruction.D5ActualAffine
end
