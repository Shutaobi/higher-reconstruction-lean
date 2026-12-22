import HigherReconstruction.DiagonalShiftRowsSelectedLHActualOperationEndpointNormalized21
import HigherReconstruction.DiagonalShiftRowsSelectedLHActualOperationInteriorNormalized21
import HigherReconstruction.DiagonalShiftRowsSelectedLHActualCoefficientFeed21

/-! The two actual higher strict-unit fields of the frozen ObjectLH
candidate. Select one occurrence of the original unit, split the true
path there, and use the matching signed endpoint or interior identity.
This does not assert the remaining square or composable Rows fields. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
open ContactDescent.Small ContactDescent.Small.SelectedCells
open ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open DiagonalTower DiagonalClasses DiagonalEnriched
open scoped Classical TensorProduct

variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (C : UnitSDR S)

private theorem selectedLHActualUnitWordSplit21 {A : Type} {a : A} {w : List A}
    (h : a ∈ w) : ∃ l r, w = (l++[a])++r := by
  induction w with
  | nil => simp at h
  | cons b w ih =>
      rcases List.mem_cons.mp h with e | h
      · subst b
        exact ⟨[],w,rfl⟩
      · obtain ⟨l,r,t⟩ := ih h
        exact ⟨b::l,r,congrArg (List.cons b) t⟩

private theorem selectedLHActualOperationTaylorUnitExceptTwo21 (w : List S.labels.Label)
    (mark : ∃ u, S.unitLabel u ∈ w) (two : w.length ≠ 2)
    (i j : Slot.{0}) (p : S.matrixIncidence.Path i j w) (ne : w ≠ []) :
    selectedLHOperationTaylor21 S C w = 0 := by
  by_cases one : w.length = 1
  · obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp one
    exact selectedLHOperationTaylor_single21 S C a
  have pos : 0 < w.length := List.length_pos_iff.mpr ne
  have big : 3 ≤ w.length := by omega
  obtain ⟨u,hu⟩ := mark
  obtain ⟨l,r,e⟩ := selectedLHActualUnitWordSplit21 hu
  subst w
  have pu : S.matrixIncidence.Path u u [S.unitLabel u] := .cons rfl rfl (.nil _)
  obtain ⟨s,left,rp⟩ := Composable.cut p
  obtain ⟨t,lp,mid⟩ := Composable.cut left
  obtain ⟨ht,hs⟩ := Composable.ends mid pu (List.cons_ne_nil _ _)
  subst t
  subst s
  cases l with
  | nil =>
      change 3 ≤ r.length+1 at big
      change selectedLHOperationTaylor21 S C (S.unitLabel u::r) = 0
      exact selectedLHActualOperationTaylor_leftHigherUnitZero21 S C rp (by omega)
  | cons a l =>
      cases r with
      | nil =>
          rw [List.append_nil, List.length_append] at big
          change 3 ≤ (a::l).length+1 at big
          rw [List.append_nil]
          exact selectedLHActualOperationTaylor_rightHigherUnitZero21 S C lp (by omega)
      | cons b r =>
          exact selectedLHActualOperationTaylor_interiorHigherUnitZero21 S C lp rp
            (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)

theorem selectedLHActualOperationFeed_unitExceptTwo21 (w : List S.labels.Label)
    (mark : ∃ u, S.unitLabel u ∈ w) (two : w.length ≠ 2)
    (i j : Slot.{0}) (p : S.matrixIncidence.Path i j w) (ne : w ≠ []) :
    selectedLHActualOperationFeed21 S C w i j p ne = 0 := by
  change selectedLHActualReadCohomologyRow21 S i j (degree S.labels.degree w+1+1)
    (selectedLHOperationTaylor21 S C w) = 0
  rw [selectedLHActualOperationTaylorUnitExceptTwo21 S C w mark two i j p ne, map_zero]

theorem selectedLHActualProjectFeed_higherUnitZero21 (w : List (Letter S))
    (mark : ∃ u, one S u ∈ w) (big : 2 ≤ w.length)
    (i j : Slot.{0}) (p : (inc S).Path i j w) (ne : w ≠ []) :
    selectedLHActualProjectFeed21 S C w i j p ne = 0 := by
  obtain ⟨_,hu⟩ := mark
  change selectedLHActualReadCohomologyRow21 S i j (degree (g S) w+0+1)
    (selectedLHProjectionTaylor21 S C w) = 0
  rw [selectedLHActualProjectionTaylor_higherUnitZero21 S C p hu big, map_zero]

#print axioms selectedLHActualOperationFeed_unitExceptTwo21
#print axioms selectedLHActualProjectFeed_higherUnitZero21
end HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
end
