import D5ActualCentralMcKayD5AmbientOrbitFiniteTermImage
import D5ActualCentralMcKayD5UpperOrbitFiniteSupportReindex

/-! The actual image of the finite ambient cutoff is the sum over the
same disjoint bounded upper support, with no coefficient counted twice. -/
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
open scoped BigOperators
universe u
variable (K : Type u) [Field K] [CharZero K]
local notation "U" => D5McKayUpperRing K

theorem originalD5AmbientOrbitCutoff_image_boundedSupport (i : K) (hi : i ^ 2 = -1)
    (s : U) (hs : originalD5UpperReflection K s = s) (D : ℕ) :
    originalD5McKayUpperAmbient K i (originalD5AmbientOrbitCutoff K i s D) =
      ∑ e ∈ originalD5UpperBoundedOrbitSupport K s D, originalD5UpperCoeffMonomial K s e := by
  classical
  calc
    _ =
      (∑ m ∈ originalD5UpperDiagonalThrough D,
        originalD5UpperCoeffMonomial K s (originalD5UpperEvenDiagonalExponent m)) +
      ((∑ p ∈ originalD5UpperPairThrough D,
        originalD5UpperCoeffMonomial K s (originalD5UpperSixLeftExponent p.1 p.2)) +
      ∑ p ∈ originalD5UpperPairThrough D,
        originalD5UpperCoeffMonomial K s (originalD5UpperSixRightExponent p.1 p.2)) := by
      simp only [originalD5AmbientOrbitCutoff, map_add, map_sum,
        originalD5AmbientOrbitDiagonalTerm_image K i hi, originalD5AmbientOrbitPairTerm_image K i hi s hs,
        Finset.sum_add_distrib, originalD5UpperCoeffMonomial]
    _ = _ := by
      rw [originalD5UpperDiagonalThrough_sum_active K s D, originalD5UpperPairThrough_left_sum_active K s D,
        originalD5UpperPairThrough_right_sum_active K s hs D, originalD5UpperDiagonalActive_sum_support K s D,
        originalD5UpperPairActive_left_sum_support K s D, originalD5UpperPairActive_right_sum_support K s D]
      have h := originalD5UpperBoundedOrbitSupport_disjoint K s D
      have hd : Disjoint (originalD5UpperDiagonalSupport K s D)
          (originalD5UpperLeftSupport K s D ∪ originalD5UpperRightSupport K s D) := by
        apply Finset.disjoint_left.mpr
        intro e he hv
        rcases Finset.mem_union.mp hv with hl | hr
        · exact Finset.disjoint_left.mp h.1 he hl
        · exact Finset.disjoint_left.mp h.2.1 he hr
      rw [originalD5UpperBoundedOrbitSupport, Finset.sum_union hd, Finset.sum_union h.2.2]

#print axioms originalD5AmbientOrbitCutoff_image_boundedSupport
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
