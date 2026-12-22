import HigherReconstruction.DiagonalShiftRowsSelectedLHSamePathLength21
import HigherReconstruction.DiagonalShiftRowsNativeSelectedLHBarHomotopy21

/-! Restrict the actual original selected tensor projector and homotopy
to true composable paths on the same mixed quiver. Both preserve length
and each endpoint; no new object labels or reduced replacement bar. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
open ContactDescent.Small ContactDescent.Small.SelectedCells
open ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open DiagonalTower DiagonalClasses DiagonalEnriched
open scoped Classical TensorProduct

variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
  (S : ShiftRows D E T) (C : UnitSDR S)

private theorem selectedLHProjectorHead_path21 {i j : Slot.{0}} {w : List (Letter S)}
    (p : (inc S).Path i j w) :
    letter (selectedLHProjectorRows21 S C w) ∈ SelectedPathLength21 S i j w.length := by
  match w with
  | [] => simp [selectedLHProjectorRows21]
  | [⟨(a,b),n,x⟩] =>
      have q : (inc S).Path a b [pos S a b n x] := .cons rfl rfl (.nil _)
      obtain ⟨ha,hb⟩ := Composable.ends p q (by simp)
      subst i
      subst j
      exact selectedRawEncodedPathOne21 S a b n (C.inc a b n (C.proj a b n (B S a b n x)))
  | a::b::w => simp [selectedLHProjectorRows21]

private theorem selectedLHHomotopyHead_path21 {i j : Slot.{0}} {w : List (Letter S)}
    (p : (inc S).Path i j w) :
    letter (selectedLHHomotopyRows21 S C w) ∈ SelectedPathLength21 S i j w.length := by
  match w with
  | [] => simp [selectedLHHomotopyRows21]
  | [⟨(a,b),n,x⟩] =>
      have q : (inc S).Path a b [pos S a b n x] := .cons rfl rfl (.nil _)
      obtain ⟨ha,hb⟩ := Composable.ends p q (by simp)
      subst i
      subst j
      let y : (Ch S a b).X (n-1+1) :=
        (sub_add_cancel n (1 : ℤ)).symm ▸ B S a b n x
      exact selectedRawEncodedPathOne21 S a b (n-1) (C.h a b (n-1) y)
  | a::b::w => simp [selectedLHHomotopyRows21]

theorem selectedLHProjectorBar_path21 {i j : Slot.{0}} {w : List (Letter S)}
    (p : (inc S).Path i j w) :
    expand (selectedLHProjectorRows21 S C) (word w) ∈ SelectedPathLength21 S i j w.length :=
  selectedExpandPathLength21 S (selectedLHProjectorRows21 S C)
    (fun q => selectedLHProjectorHead_path21 S C q) p

theorem selectedLHBarHomotopy_path21 {i j : Slot.{0}} {w : List (Letter S)}
    (p : (inc S).Path i j w) :
    selectedLHBarHomotopy21 S C (word w) ∈ SelectedPathLength21 S i j w.length := by
  have site {a b : Slot.{0}} {v : List (Letter S)} (q : (inc S).Path a b v) :
      letter (selectedLHHomotopyRows21 S C v) ∈ Supported k
        (fun u : List (Letter S) => (inc S).Path a b u ∧ u.length+0 = v.length) := by
    simpa only [Nat.add_zero] using selectedLHHomotopyHead_path21 S C q
  simpa only [Nat.add_zero] using selectedMarkedPathDrop21 S
    (expand (selectedLHProjectorRows21 S C)) (fun q => selectedLHProjectorBar_path21 S C q)
    (selectedLHHomotopyRows21 S C) 0 site p

#print axioms selectedLHProjectorBar_path21
#print axioms selectedLHBarHomotopy_path21
end HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
end
