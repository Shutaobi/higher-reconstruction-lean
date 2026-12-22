import HigherReconstruction.DiagonalShiftRowsSelectedLHActualUnaryBar21
import HigherReconstruction.HHBarSmithParity

/-! Actual signed B1 is an odd coderivation for the selected native
mixed quiver. The degree proof uses the original degree (n-1) of
the raw letter and the degree n of its native differential. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
open ContactDescent.Small ContactDescent.Small.SelectedCells
open ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open DiagonalTower DiagonalClasses DiagonalEnriched
open Characteristic.Unfold
open scoped Classical TensorProduct

variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
  (S : ShiftRows D E T)

theorem selectedLHUnaryDifferentialRows_grade21 (w : List (Letter S))
    (a : Letter S) (ha : a ∈ (selectedLHUnaryDifferentialRows21 S w).support) :
    g S a = degree (g S) w + 1 := by
  cases w with
  | nil => simp [selectedLHUnaryDifferentialRows21] at ha
  | cons b w =>
      cases w with
      | nil =>
          rcases b with ⟨⟨i,j⟩,n,b⟩
          have hx : a ∈ (encode S i j (n+1) ((Ch S i j).d n (B S i j n b))).support := by
            simpa only [selectedLHUnaryDifferentialRows21, raw, diff, Finsupp.support_neg] using ha
          have h := (encode_typed S i j (n+1) _ a hx).2
          simp only [degree, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, add_zero, g] at h ⊢
          omega
      | cons b' w => simp [selectedLHUnaryDifferentialRows21] at ha

theorem selectedLHBarB1_odd21 : Odd (g S) (selectedLHBarB121 S) :=
  insertion_odd (g S) (selectedLHUnaryDifferentialRows21 S)

theorem selectedLHBarB1_parity21 :
    (parity (g S)).comp (selectedLHBarB121 S) = -((selectedLHBarB121 S).comp (parity (g S))) := by
  have hp : Parity (g S) (g S) 1 (selectedLHUnaryDifferentialRows21 S) := by
    intro w a ha
    rw [selectedLHUnaryDifferentialRows_grade21 S w a ha]
    rfl
  exact LinearMap.ext (Smith.insert_sign hp)

#print axioms selectedLHUnaryDifferentialRows_grade21
#print axioms selectedLHBarB1_odd21
#print axioms selectedLHBarB1_parity21
end HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
end
