import HigherReconstruction.DiagonalBRTVBoundedQuotientInternalNCompat
import HigherReconstruction.DiagonalBRTVBoundedQuotientMergeNCompat
import HigherReconstruction.DiagonalBRTVBoundedQuotientSquareZeroAll
import HigherReconstruction.DiagonalBRTVBoundedQuotientSquareTwoMiddle
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open BoundedCoh
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B : BoundedCoh R}
theorem dmN_base_zero (q : ℤ) :
    (internalN k K A 0 B (q+1)).comp (mergeN k K A 0 B q) +
      (mergeN k K A 0 B (q+1)).comp (internalN k K A 1 B q) = 0 := by
  simp only [internalN_zero, internalN_one, mergeN_zero]
  change squareZeroBlock k K (A:=A) (B:=B) q = 0
  exact squareZeroBlock_zero k K (A:=A) (B:=B) q
theorem dmN_base_one (q : ℤ) :
    (internalN k K A 1 B (q+1)).comp (mergeN k K A 1 B q) +
      (mergeN k K A 1 B (q+1)).comp (internalN k K A 2 B q) = 0 := by
  simp only [internalN_one, internalN_two, mergeN_one]
  change squareTwoMiddle k K (A:=A) (B:=B) q = 0
  exact squareTwoMiddle_zero k K (A:=A) (B:=B) q
#print axioms dmN_base_zero
#print axioms dmN_base_one
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
