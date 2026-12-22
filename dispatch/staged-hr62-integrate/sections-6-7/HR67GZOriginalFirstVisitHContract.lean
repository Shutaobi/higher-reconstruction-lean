import HigherReconstruction.HR67ActualFirstVisitHContract
import HigherReconstruction.GZLiteralDifferential

/-! Specialization to the same literal original E and its pathChart.
The defect at zero h-count is restriction to the original paths avoiding e. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor Pieces.Products
open scoped Classical
universe u
variable {k I J : Type u} [Field k] {q : GradedQuiver I J}

def originalNativeFirstVisitH (E : CoefficientDifferential (k:=k) (gamma q)) (e : I) :
    Module.End k ((E.differential.algebra e).pointed.corners.pieces.Total) :=
  (E.differential.pathChart e).model.nativeFirstVisitH

theorem originalNativeFirstVisitH_contract
    (E : CoefficientDifferential (k:=k) (gamma q)) (e : I)
    (x : (E.differential.algebra e).pointed.corners.pieces.Total) :
    let D := (E.differential.algebra e).pointed
    let M := (E.differential.pathChart e).model
    D.cuts.replaceH (originalNativeFirstVisitH E e x) +
        originalNativeFirstVisitH E e (D.cuts.replaceH x) =
      x - put (P:=D.corners.pieces) 0 (transpose M.mask (x 0)) :=
  (E.differential.pathChart e).model.nativeFirstVisitH_contract x

theorem originalNativeFirstVisit_mask_word
    (E : CoefficientDifferential (k:=k) (gamma q)) (e : I)
    (x : (E.differential.algebra e).pointed.corners.pieces.Total) (p : (gamma q).Path) :
    let M := (E.differential.pathChart e).model
    transpose M.mask (x 0) (test k I (Letter I J) (gamma q) p) =
      if (gamma q).Visits e p then 0 else x 0 (test k I (Letter I J) (gamma q) p) := by
  let M := (E.differential.pathChart e).model
  let w := test k I (Letter I J) (gamma q) p
  change x 0 (M.mask w) = if (gamma q).Visits e p then 0 else x 0 w
  have hb : M.b p = w := by
    apply separated (k:=k)
    intro f
    calc
      f (M.b p) = (E.differential.pathChart e).values f p :=
        (E.differential.pathChart e).eval f p
      _ = f w := chart_test f p
  have ht : M.t p.start p.arrows = w := (M.valid p.start p.arrows p.valid).trans hb
  have hm : M.mask w = if (gamma q).Visits e p then 0 else w := by
    rw [← ht]
    exact M.mask_t p.start p.arrows
  rw [hm]
  by_cases hp : (gamma q).Visits e p
  · rw [if_pos hp, if_pos hp, map_zero]
  · rw [if_neg hp, if_neg hp]

#print axioms originalNativeFirstVisitH_contract
#print axioms originalNativeFirstVisit_mask_word
end HigherReconstruction.PCDual.GZ.Literal
end
