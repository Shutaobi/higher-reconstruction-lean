import HigherReconstruction.HR67GZOriginalTimeAggregate
import HigherReconstruction.HR67GZOriginalNativeLengthProduct

/-! The bounded length-two array of the actual original signed moment.
At a loop both orders remain distinct, and no other output length can
contribute to this literal convolution. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords
open CompletedQuotient CompletedGinzburg Literal
open scoped Classical BigOperators
universe u
variable {k I J : Type u} [Field k] (q : GradedQuiver I J)

def originalMomentTwoCoefficients (s : Finset J)
    (p : {p : (PCDual.GZ.gamma q).Path // p.arrows.length = 2}) : k :=
  ∑ a ∈ s,
    ((if q.src a = p.val.start ∧ p.val.arrows = [original a, reverse a] then 1 else 0) -
      (if q.dst a = p.val.start ∧ p.val.arrows = [reverse a, original a] then 1 else 0))

private theorem originalUncutMoment_coeff_at_start (s : Finset J) (p : (PCDual.GZ.gamma q).Path) :
    originalUncutMoment (k:=k) q s p = bracket q k s p.start p := by
  have h := (originalCoefficientVertex_left p.start (originalUncutMoment (k:=k) q s) p).trans
    (if_pos rfl)
  exact h.symm.trans (congrFun (originalUncutMoment_project (k:=k) q s p.start) p)

theorem originalMomentTwoCoefficients_read (s : Finset J)
    (p : {p : (PCDual.GZ.gamma q).Path // p.arrows.length = 2}) :
    originalMomentTwoCoefficients (k:=k) q s p = originalUncutMoment (k:=k) q s p.val := by
  rw [originalUncutMoment_coeff_at_start]
  unfold originalMomentTwoCoefficients
  symm
  simpa only [eq_self_iff_true, true_and] using
    (originalTime_bracket_support_value (k:=k) (q:=q) s p.val.start p.val)

theorem originalUncutMoment_eq_twoZeroExtend (s : Finset J) :
    originalLengthZeroExtend (PCDual.GZ.gamma q) 2 (originalMomentTwoCoefficients (k:=k) q s) =
      originalUncutMoment (k:=k) q s := by
  funext p
  by_cases hp : p.arrows.length = 2
  · let p' : {p : (PCDual.GZ.gamma q).Path // p.arrows.length = 2} := ⟨p, hp⟩
    exact (originalLengthZeroExtend_read (PCDual.GZ.gamma q) 2 (originalMomentTwoCoefficients (k:=k) q s)
      p').trans (originalMomentTwoCoefficients_read q s p')
  · change (if h : p.arrows.length = 2 then
        originalMomentTwoCoefficients (k:=k) q s ⟨p, h⟩ else 0) = _
    rw [dif_neg hp, originalUncutMoment_coeff_at_start]
    exact (originalTime_bracket_off_length_two (k:=k) (q:=q) s p.start p hp).symm

#print axioms originalMomentTwoCoefficients_read
#print axioms originalUncutMoment_eq_twoZeroExtend
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
