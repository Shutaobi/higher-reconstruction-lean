import HigherReconstruction.HR67GZOriginalNativeHeadHTest
import HigherReconstruction.HR67GZOriginalTimeAggregatePC

/-! Coefficientwise finite sum for the same actual free-leading h
and original time generator. This is the fixed head test only, not
a proposed comparison of all h-skeleton rows. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor
open scoped Classical BigOperators
variable {k J : Type} [Field k] [Fintype J] {q : GradedQuiver (Option Unit) J}

theorem originalNativeHeadTime_d_signed_sum
    (E : CoefficientDifferential (k:=k) (gamma q))
    (hMoment : ((E.differential.pc (none : Option Unit)).space.data.pc.d) (originalTotalPCTime E) =
      originalTotalPCMoment E)
    (p : (gamma q).Path) (hp : p.start = none) :
    let D := (E.differential.algebra (none : Option Unit)).pointed
    let x := (E.differential.pathChart (none : Option Unit)).single none [time none]
    D.bar.d (D.actualHeadHWord x) 1 (originalNativeHeadHTest E none p) =
      ∑ a ∈ (Finset.univ : Finset J),
        ((if q.dst a = none ∧ p.arrows = [reverse a, original a] then (1 : k) else 0) -
         (if q.src a = none ∧ p.arrows = [original a, reverse a] then (1 : k) else 0)) := by
  let D := (E.differential.algebra (none : Option Unit)).pointed
  let x := (E.differential.pathChart (none : Option Unit)).single none [time none]
  change D.bar.d (D.actualHeadHWord x) 1 (originalNativeHeadHTest E none p) = _
  have hm := congrFun (originalPCTime_d_from_total_moment E hMoment (none : Option Unit)) p
  rw [E.read_d] at hm
  have hx : E.d (chart.values x) p = bracket q k Finset.univ none p := hm
  rw [originalNativeHeadH_d_read E none x p hp, hx, originalTime_bracket_support_value,
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro a _
  simp only [neg_sub, hp, true_and]

#print axioms originalNativeHeadTime_d_signed_sum
end HigherReconstruction.PCDual.GZ.Literal
end
