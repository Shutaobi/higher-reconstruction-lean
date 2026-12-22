import HigherReconstruction.DiagonalShiftRowsSelectedLHActualUnaryBarGrade21
import HigherReconstruction.HHBarSmithParity

/-! The same original B₁–parity statements. Keep the actual native degree
proof in a separate checked file; only pointwise signed insertion is used
here, at the fixed Taylor term and suspended grade. -/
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

theorem selectedLHBarB1_odd21 : Odd (g S) (selectedLHBarB121 S) :=
  insertion_odd (g S) (selectedLHUnaryDifferentialRows21 S)

theorem selectedLHBarB1_parity21 :
    (parity (g S)).comp (selectedLHBarB121 S) = -((selectedLHBarB121 S).comp (parity (g S))) := by
  let m : List (Letter S) → Letters k (Letter S) := selectedLHUnaryDifferentialRows21 S
  have hp : Parity (g S) (g S) 1 m := by
    intro w a ha
    have e : g S a = degree (g S) w + 1 := selectedLHUnaryDifferentialRows_grade21 S w a ha
    exact congrArg (fun v : ℤ => v % 2) e
  apply HHBarMap.ext_word
  intro w
  change parity (g S) (insertionBar (g S) m (word w)) =
    -insertionBar (g S) m (parity (g S) (word w))
  exact Smith.insert_sign (g := g S) (m := m) hp (word w)

#print axioms selectedLHBarB1_odd21
#print axioms selectedLHBarB1_parity21
end HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
end
