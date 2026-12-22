import HigherReconstruction.DiagonalBRTVBoundedQuotientSquareSigns

namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open BoundedCoh
universe u
variable {R : Type u} [CommRing R]

private theorem mergeN_sign_add (b c : ℤ) :
    degreeSign R (b+c) = degreeSign R b * degreeSign R c := by
  by_cases hb : b % 2 = 0 <;> by_cases hc : c % 2 = 0
  · have hs : (b+c) % 2 = 0 := by omega
    simp [degreeSign, hb, hc, hs]
  · have hs : (b+c) % 2 ≠ 0 := by omega
    simp [degreeSign, hb, hc, hs]
  · have hs : (b+c) % 2 ≠ 0 := by omega
    simp [degreeSign, hb, hc, hs]
  · have hs : (b+c) % 2 = 0 := by omega
    simp [degreeSign, hb, hc, hs]

theorem adjacent_merge_sign_word (b c : ℤ) :
    degreeSign R c * degreeSign R (b+c) +
      (degreeSign R (c-1) * degreeSign R b) * degreeSign R c = 0 := by
  rw [degreeSign_pred_word, mergeN_sign_add, neg_mul, neg_mul, ← mul_assoc, add_neg_cancel]

theorem disjoint_merge_sign_word (b c : ℤ) :
    degreeSign R c * degreeSign R (b+c-1) +
      (degreeSign R (c-1) * degreeSign R (b-1)) * degreeSign R c = 0 := by
  rw [degreeSign_pred_word (R:=R) (b+c), degreeSign_pred_word (R:=R) c,
    degreeSign_pred_word (R:=R) b, mergeN_sign_add]
  simp only [mul_neg, neg_mul, neg_neg, mul_assoc, neg_add_cancel]

#print axioms adjacent_merge_sign_word
#print axioms disjoint_merge_sign_word
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
