import HigherReconstruction.HR67GZOriginalHeadTimeAugmentationWord
import HigherReconstruction.HR67GZOriginalNativeHeadTimeSplitTests

/-! The same actual h·t_none has only its zero-h and one-h output
blocks. Read each retained block against the original projected tests. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor Pieces.Products
open scoped Classical TensorProduct BigOperators

variable {k J : Type} [Field k] {q : GradedQuiver (Option Unit) J}

/-- On this actual one-h input the original diagonal and adjacent face
both see a zero input in every slot at least two. -/
theorem originalNativeHeadTime_d_ge_two
    (E : CoefficientDifferential (k:=k) (gamma q)) (n : ℕ) (hn : 2 ≤ n) :
    let D := (E.differential.algebra (none : Option Unit)).pointed
    let x := (E.differential.pathChart (none : Option Unit)).single none [time none]
    D.bar.d (D.actualHeadHWord x) n = 0 := by
  let D := (E.differential.algebra (none : Option Unit)).pointed
  let x := (E.differential.pathChart (none : Option Unit)).single none [time none]
  change D.cuts.faces.d (D.actualHeadHWord x) n = 0
  rw [D.actualHeadHWord_put, Pieces.Faces.d_apply,
    put_other 1 n (by omega), put_other 1 (n+1) (by omega),
    map_zero, map_zero, zero_add]

/-- Equality in the actual dependent product of h-slots, before
specializing the value of the original internal time differential. -/
theorem originalNativeHeadTime_d_two_slots
    (E : CoefficientDifferential (k:=k) (gamma q)) :
    let D := (E.differential.algebra (none : Option Unit)).pointed
    let x := (E.differential.pathChart (none : Option Unit)).single none [time none]
    D.bar.d (D.actualHeadHWord x) =
      put (P:=D.corners.pieces) 0 (D.mul D.e x) +
        put (P:=D.corners.pieces) 1
          (-pairing D.eL.e (D.r.cut (E.discreteModel.pc.d x))) := by
  let D := (E.differential.algebra (none : Option Unit)).pointed
  let x := (E.differential.pathChart (none : Option Unit)).single none [time none]
  change D.bar.d (D.actualHeadHWord x) = _
  funext n
  rw [Pi.add_apply]
  match n with
  | 0 =>
    rw [put_apply, put_other 1 0 (by decide), add_zero]
    exact D.actualBarHeadH_d_slot_zero x
  | 1 =>
    rw [put_other 0 1 (by decide), put_apply, zero_add]
    exact D.actualHeadHWord_d_slot_one x
  | n+2 =>
    rw [put_other 0 (n+2) (by omega), put_other 1 (n+2) (by omega), add_zero]
    exact originalNativeHeadTime_d_ge_two E (n+2) (by omega)

/-- The same two supported slots read the original time atom and the
signed finite moment sum, respectively; the moment equation is used
only by the one-h coefficient. -/
theorem originalNativeHeadTime_d_literal_slot_reads [Fintype J]
    (E : CoefficientDifferential (k:=k) (gamma q))
    (hMoment : ((E.differential.pc (none : Option Unit)).space.data.pc.d)
      (originalTotalPCTime E) = originalTotalPCMoment E) :
    let D := (E.differential.algebra (none : Option Unit)).pointed
    let x := (E.differential.pathChart (none : Option Unit)).single none [time none]
    (∀ p : (gamma q).Path,
      D.bar.d (D.actualHeadHWord x) 0
          (test k (Option Unit) (Letter (Option Unit) J) (gamma q) p) =
        atom (k:=k) (q:=gamma q) none [time none] p) ∧
    (∀ l r : (gamma q).Path, r.start = none →
      D.bar.d (D.actualHeadHWord x) 1 (originalNativeOneHSplitTest E none l r) =
        if l.start = none ∧ l.arrows = [] then
          ∑ a ∈ (Finset.univ : Finset J),
            ((if q.dst a = none ∧ r.arrows = [reverse a, original a] then (1 : k) else 0) -
             (if q.src a = none ∧ r.arrows = [original a, reverse a] then (1 : k) else 0))
        else 0) ∧
    (∀ n : ℕ, 2 ≤ n → D.bar.d (D.actualHeadHWord x) n = 0) := by
  exact ⟨originalNativeHeadTime_augmentation_word E,
    originalNativeHeadTime_d_split_signed_sum E hMoment,
    originalNativeHeadTime_d_ge_two E⟩

#print axioms originalNativeHeadTime_d_ge_two
#print axioms originalNativeHeadTime_d_two_slots
#print axioms originalNativeHeadTime_d_literal_slot_reads
end HigherReconstruction.PCDual.GZ.Literal
end
