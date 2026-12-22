import HigherReconstruction.DiagonalShiftRowsSelectedLHActualTensorIncidence21

/-! The actual selected P and I cannot turn a broken word into a
composable one. This is backward reflection of the very same endpoints
on every supported word, not a new incidence convention. It is used to
identify the typed coefficient feeds on broken words as well as on the
true paths handled by the forward incidence theorem. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
open ContactDescent.Small ContactDescent.Small.SelectedCells
open ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open DiagonalTower DiagonalClasses DiagonalEnriched
open scoped Classical TensorProduct

section Reflection
variable {k A B O : Type} [Field k]

private theorem selectedLHActualReflectSingle21 (X : Incidence A O)
    (Y : Incidence B O) (a : A) {x : Words k B}
    (h : x ∈ Supported k (fun v : List B =>
      Y.Path (X.source a) (X.target a) v ∧ v.length = 1)) :
    x ∈ Supported k (Composable.Reflects X Y [a]) := by
  refine supported_imp h ?_
  intro v hv i j p
  have ne : v ≠ [] := by
    intro e
    subst v
    simp at hv
  obtain ⟨hi,hj⟩ := Composable.ends p hv.1 ne
  subst i
  subst j
  exact .cons rfl rfl (.nil _)

private theorem selectedLHActualDiagonalReflect21 (f : Letters k A →ₗ[k] Letters k B)
    (X : Incidence A O) (Y : Incidence B O)
    (single : ∀ a, letter (f (Finsupp.single a 1)) ∈ Supported k (Composable.Reflects X Y [a]))
    (w : List A) :
    BarTriangular.diagonal f (word w) ∈ Supported k (Composable.Reflects X Y w) := by
  induction w with
  | nil =>
      rw [word_nil, map_one, ← word_nil]
      apply supported_word
      intro i j p
      cases p
      exact .nil _
  | cons a w ih =>
      rw [BarTriangular.diagonal_word, BarTriangular.diagonal_word, List.map_cons,
        List.prod_cons]
      exact supported_mul (single a) ih (fun _ _ => Composable.join)

private theorem selectedLHActualDiagonalSingle21 (f : Letters k A →ₗ[k] Letters k B) (a : A) :
    BarTriangular.diagonal f (word [a]) = letter (f (Finsupp.single a 1)) := by
  rw [BarTriangular.diagonal_word]
  change letter (f (Finsupp.single a 1)) * 1 = _
  rw [mul_one]

end Reflection

variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (C : UnitSDR S)

theorem selectedLHTensorProjection_reflects21 (w : List (Letter S)) :
    selectedLHTensorProjection21 S C (word w) ∈
      Supported k (Composable.Reflects (inc S) S.matrixIncidence w) := by
  change BarTriangular.diagonal (selectedUnitSDRUnary21 S C) (word w) ∈ _
  apply selectedLHActualDiagonalReflect21
  intro a
  have p : (inc S).Path ((inc S).source a) ((inc S).target a) [a] :=
    .cons rfl rfl (.nil _)
  apply selectedLHActualReflectSingle21 (inc S) S.matrixIncidence a
  rw [← selectedLHActualDiagonalSingle21]
  change selectedLHTensorProjection21 S C (word [a]) ∈ _
  exact supported_imp (selectedLHTensorProjection_incidenceGrade21 S C p) (fun _ h => h.1)

theorem selectedLHTensorInclusion_reflects21 (w : List S.labels.Label) :
    selectedLHTensorInclusion21 S C (word w) ∈
      Supported k (Composable.Reflects S.matrixIncidence (inc S) w) := by
  change BarTriangular.diagonal (selectedLHCohomologyInclusionUnary21 S C) (word w) ∈ _
  apply selectedLHActualDiagonalReflect21
  intro a
  have p : S.matrixIncidence.Path (S.matrixIncidence.source a) (S.matrixIncidence.target a) [a] :=
    .cons rfl rfl (.nil _)
  apply selectedLHActualReflectSingle21 S.matrixIncidence (inc S) a
  rw [← selectedLHActualDiagonalSingle21]
  change selectedLHTensorInclusion21 S C (word [a]) ∈ _
  exact supported_imp (selectedLHTensorInclusion_incidenceGrade21 S C p) (fun _ h => h.1)

#print axioms selectedLHTensorProjection_reflects21
#print axioms selectedLHTensorInclusion_reflects21
end HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
end
