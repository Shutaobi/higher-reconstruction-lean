import HigherReconstruction.HR67OriginalNativeFirstSurvivingRestriction

/-! The original surviving first jet has a unique full degree-zero
array supported on those short paths. Both zero extensions are in
the literal, not reindexed, Ginzburg alphabet. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedQuotient CompletedGinzburg PCTensor
open scoped Classical
variable {J : Type} (q : GradedQuiver (Option Unit) J)
    (k : Type) [Field k]

local notation "L" => (pathLength (q:=q))
local notation "Keep" => OriginalNativeFirstSurvivingPath q
local notation "V₀" => (PathDegree q 0 → k)

def originalNativeFirstSurvivingArrayLift (y : Keep → k) : V₀ :=
  JetQuotient.extend L 1 (originalNativeFirstSurvivingZeroExtend q k y)

theorem originalNativeFirstSurvivingArrayLift_cut (y : Keep → k) :
    JetQuotient.cut L 1 (originalNativeFirstSurvivingArrayLift q k y) =
      originalNativeFirstSurvivingZeroExtend q k y :=
  JetQuotient.cut_extend L 1 (originalNativeFirstSurvivingZeroExtend q k y)

theorem originalNativeFirstSurvivingArrayLift_read (y : Keep → k) :
    originalNativeFirstSurvivingRestrict q k
      (JetQuotient.cut L 1 (originalNativeFirstSurvivingArrayLift q k y)) = y :=
  (congrArg (originalNativeFirstSurvivingRestrict q k)
    (originalNativeFirstSurvivingArrayLift_cut q k y)).trans
    (originalNativeFirstSurvivingRestrict_leftInverse q k y)

theorem originalNativeFirstSurvivingArrayLift_off (y : Keep → k)
    (p : PathDegree q 0) (h : ¬ L p ≤ 1 ∨ q.Visits none p.val) :
    originalNativeFirstSurvivingArrayLift q k y p = 0 := by
  change (if s : L p ≤ 1 then originalNativeFirstSurvivingZeroExtend q k y ⟨p,s⟩ else 0) = 0
  rcases h with h | h
  · exact dif_neg h
  · by_cases s : L p ≤ 1
    · rw [dif_pos s]
      exact originalNativeFirstSurvivingZeroExtend_off q k y ⟨p,s⟩ h
    · exact dif_neg s

theorem originalNativeFirstSurvivingArrayLift_unique (y : Keep → k) (z : V₀)
    (hread : originalNativeFirstSurvivingRestrict q k (JetQuotient.cut L 1 z) = y)
    (hoff : ∀ p, (¬ L p ≤ 1 ∨ q.Visits none p.val) → z p = 0) :
    z = originalNativeFirstSurvivingArrayLift q k y := by
  funext p
  by_cases hl : L p ≤ 1
  · by_cases hv : q.Visits none p.val
    · exact (hoff p (Or.inr hv)).trans
        (originalNativeFirstSurvivingArrayLift_off q k y p (Or.inr hv)).symm
    · let a : Keep := ⟨⟨p,hl⟩,hv⟩
      have hz : z p = y a := congrFun hread a
      have hy : originalNativeFirstSurvivingArrayLift q k y p = y a :=
        congrFun (originalNativeFirstSurvivingArrayLift_read q k y) a
      exact hz.trans hy.symm
  · exact (hoff p (Or.inl hl)).trans
      (originalNativeFirstSurvivingArrayLift_off q k y p (Or.inl hl)).symm

#print axioms originalNativeFirstSurvivingArrayLift_cut
#print axioms originalNativeFirstSurvivingArrayLift_read
#print axioms originalNativeFirstSurvivingArrayLift_off
#print axioms originalNativeFirstSurvivingArrayLift_unique
end HigherReconstruction.PCDual.GZ.Literal
end
