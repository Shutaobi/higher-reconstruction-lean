import HigherReconstruction.HR67GZOriginalHeadHZeroAugmentation
import HigherReconstruction.HR67ActualBarHeadHBlock

/-! The actual lower h-slot coefficient on a variable original word
test. The input is the same fixed h·t_none. Its zero-h block does not
use the moment relation, which contributes only to the retained h. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor
open scoped Classical
variable {k J : Type} [Field k] {q : GradedQuiver (Option Unit) J}

theorem originalNativeHeadTime_augmentation_word
    (E : CoefficientDifferential (k:=k) (gamma q)) (p : (gamma q).Path) :
    let D := (E.differential.algebra (none : Option Unit)).pointed
    let x := (E.differential.pathChart (none : Option Unit)).single none [time none]
    D.bar.d (D.actualHeadHWord x) 0
        (test k (Option Unit) (Letter (Option Unit) J) (gamma q) p) =
      atom (k:=k) (q:=gamma q) none [time none] p := by
  let D := (E.differential.algebra (none : Option Unit)).pointed
  let x := (E.differential.pathChart (none : Option Unit)).single none [time none]
  change D.bar.d (D.actualHeadHWord x) 0
      (test k (Option Unit) (Letter (Option Unit) J) (gamma q) p) = _
  rw [Pointed.actualHeadHWord, D.actualBarHeadH_d_slot_zero]
  have hm : D.mul D.e x = convolution (vertex none) x := by
    change (E.differential.algebra (none : Option Unit)).pointed.mul (vertex none) x = _
    rw [AlgebraData.mul_eq]
    all_goals rfl
  rw [hm]
  change chart.values (convolution (vertex (k:=k) (q:=gamma q) none) x) p = _
  rw [CoefficientDifferential.coeff_mul]
  have he : chart.values (vertex (k:=k) (q:=gamma q) none) =
      atom (k:=k) (q:=gamma q) none [] := by
    rw [vertex, LinearEquiv.apply_symm_apply]
    all_goals
      funext w
      by_cases h : w.start = none ∧ w.arrows = []
      · simp [atom, h]
      · simp [atom, h]
  have ht : chart.values x = atom (k:=k) (q:=gamma q) none [time none] := by
    change (E.differential.pathChart (none : Option Unit)).values
      ((E.differential.pathChart (none : Option Unit)).single none [time none]) = _
    rw [PathChart.single, LinearEquiv.apply_symm_apply]
    all_goals
      funext w
      by_cases h : w.start = none ∧ w.arrows = [time none]
      · simp [atom, h]
      · simp [atom, h]
  rw [he, ht, originalCoefficientVertex_left]
  by_cases h : p.start = none
  · rw [if_pos h]
  · rw [if_neg h]
    simp [atom, h]

#print axioms originalNativeHeadTime_augmentation_word
end HigherReconstruction.PCDual.GZ.Literal
end
