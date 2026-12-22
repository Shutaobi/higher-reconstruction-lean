import HigherReconstruction.DiagonalShiftRowsSelectedLHActualUnaryBar21

/-! Integer degree of the literal signed unary row. Fix the native Hom
block before looking at its encoding; only the resulting ℤ expression is
normalized. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
open ContactDescent.Small ContactDescent.Small.SelectedCells
open ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation HHBarMap
open DiagonalTower DiagonalClasses DiagonalEnriched
open scoped Classical TensorProduct

variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T)

private theorem selectedLHUnaryDifferentialAtomGrade21 (i j : Slot.{0}) (n : ℤ)
    (b : IX S i j n) (a : Letter S)
    (ha : a ∈ (selectedLHUnaryDifferentialRows21 S [pos S i j n b]).support) :
    g S a = degree (g S) [pos S i j n b] + 1 := by
  change a ∈ (-(encode S i j (n+1) ((Ch S i j).d n (B S i j n b)))).support at ha
  rw [Finsupp.support_neg] at ha
  have h := (encode_typed S i j (n+1) ((Ch S i j).d n (B S i j n b)) a ha).2
  change g S a = (n-1+0)+1
  omega

theorem selectedLHUnaryDifferentialRows_grade21 (w : List (Letter S))
    (a : Letter S) (ha : a ∈ (selectedLHUnaryDifferentialRows21 S w).support) :
    g S a = degree (g S) w + 1 := by
  match w with
  | [] => simp [selectedLHUnaryDifferentialRows21] at ha
  | [⟨(i,j),n,b⟩] => exact selectedLHUnaryDifferentialAtomGrade21 S i j n b a ha
  | b::b'::w => simp [selectedLHUnaryDifferentialRows21] at ha

#print axioms selectedLHUnaryDifferentialRows_grade21
end HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
end
