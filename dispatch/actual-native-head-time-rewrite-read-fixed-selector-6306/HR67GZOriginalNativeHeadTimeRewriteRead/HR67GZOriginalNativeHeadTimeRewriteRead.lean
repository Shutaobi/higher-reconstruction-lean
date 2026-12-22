import HigherReconstruction.HR67GZOriginalNativeHeadHTest
import HigherReconstruction.HR67GZOriginalHeadTimeMomentCoefficient
import HigherReconstruction.HR67GZOriginalTimeAggregatePC

/-! One literal native h-block coefficient agrees with evaluation of the
actual marked rewrite term. The uncut E and original free vertex none
are unchanged; this is not a comparison of the whole row system. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor
open scoped Classical
variable {k J : Type} [Field k] [Fintype J] {q : GradedQuiver (Option Unit) J}

-- Keep the original skeleton selector used in the universe-polymorphic
-- marked RewriteTerm when specializing its vertex set to Option Unit.
local instance : DecidableEq (Option Unit) := fun i j => Classical.propDecidable (i = j)

theorem originalNativeHeadTime_d_rewrite_entry
    (E : CoefficientDifferential (k:=k) (gamma q))
    (hMoment : ((E.differential.pc (none : Option Unit)).space.data.pc.d) (originalTotalPCTime E) =
      originalTotalPCMoment E)
    (a : J) (ha : q.src a = none) :
    let D := (E.differential.algebra (none : Option Unit)).pointed
    let x := (E.differential.pathChart (none : Option Unit)).single none [time none]
    let p := originalHeadMomentPath q none a ha
    D.bar.d (D.actualHeadHWord x) 1 (originalNativeHeadHTest E none p) =
      (gamma q).evalRow none
        (Pi.single (originalHeadInsertedH (gamma q) none (originalHeadTimePath q none) rfl) (1 : k))
        [originalHeadTimeRewriteTerm (k:=k) q none a ha] := by
  let D := (E.differential.algebra (none : Option Unit)).pointed
  let x := (E.differential.pathChart (none : Option Unit)).single none [time none]
  let p := originalHeadMomentPath q none a ha
  change D.bar.d (D.actualHeadHWord x) 1 (originalNativeHeadHTest E none p) = _
  rw [originalNativeHeadH_d_read E none x p rfl, originalHeadTimeRewriteTerm_eval]
  have hm := congrFun (originalPCTime_d_from_total_moment E hMoment (none : Option Unit)) p
  rw [E.read_d] at hm
  have hx : E.d (chart.values x) p = bracket q k Finset.univ none p := hm
  have hOne : bracket q k Finset.univ none p = 1 :=
    originalHeadMomentPath_bracket q none a ha
  rw [hx, hOne]

#print axioms originalNativeHeadTime_d_rewrite_entry
end HigherReconstruction.PCDual.GZ.Literal
end
