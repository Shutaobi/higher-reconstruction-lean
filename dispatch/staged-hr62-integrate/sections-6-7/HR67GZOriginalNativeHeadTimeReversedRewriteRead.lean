import HigherReconstruction.HR67GZOriginalNativeHeadHTest
import HigherReconstruction.HR67GZOriginalHeadTimeReversedRewriteTerm
import HigherReconstruction.HR67GZOriginalTimeAggregatePC

/-! The actual coefficient of h·(a* a) in d(h·t_none) is the
positively signed target-oriented marked rewrite coefficient. It
uses the same uncut E and the same total-moment relation as the
source-oriented calculation, not a differential of a reverse arrow. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor
open scoped Classical
variable {k J : Type} [Field k] [Fintype J] {q : GradedQuiver (Option Unit) J}

-- Keep the original skeleton selector used in the universe-polymorphic
-- marked RewriteTerm when specializing its vertex set to Option Unit.
local instance : DecidableEq (Option Unit) := fun i j => Classical.propDecidable (i = j)

theorem originalNativeHeadTime_d_reversed_rewrite_entry
    (E : CoefficientDifferential (k:=k) (gamma q))
    (hMoment : ((E.differential.pc (none : Option Unit)).space.data.pc.d) (originalTotalPCTime E) =
      originalTotalPCMoment E)
    (a : J) (ha : q.dst a = none) :
    let D := (E.differential.algebra (none : Option Unit)).pointed
    let x := (E.differential.pathChart (none : Option Unit)).single none [time none]
    let p := originalHeadReversedMomentPath q none a ha
    D.bar.d (D.actualHeadHWord x) 1 (originalNativeHeadHTest E none p) =
      (gamma q).evalRow none
        (Pi.single (originalHeadInsertedH (gamma q) none (originalHeadTimePath q none) rfl) (1 : k))
        [originalHeadTimeReversedRewriteTerm (k:=k) q none a ha] := by
  let D := (E.differential.algebra (none : Option Unit)).pointed
  let x := (E.differential.pathChart (none : Option Unit)).single none [time none]
  let p := originalHeadReversedMomentPath q none a ha
  change D.bar.d (D.actualHeadHWord x) 1 (originalNativeHeadHTest E none p) = _
  rw [originalNativeHeadH_d_read E none x p rfl, originalHeadTimeReversedRewriteTerm_eval]
  have hm := congrFun (originalPCTime_d_from_total_moment E hMoment (none : Option Unit)) p
  rw [E.read_d] at hm
  have hx : E.d (chart.values x) p = bracket q k Finset.univ none p := hm
  have hNeg : bracket q k Finset.univ none p = -1 :=
    originalHeadReversedMomentPath_bracket q none a ha
  rw [hx, hNeg, neg_neg]

#print axioms originalNativeHeadTime_d_reversed_rewrite_entry
end HigherReconstruction.PCDual.GZ.Literal
end
