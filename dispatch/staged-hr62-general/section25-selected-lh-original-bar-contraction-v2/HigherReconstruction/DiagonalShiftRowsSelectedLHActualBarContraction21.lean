import HigherReconstruction.DiagonalShiftRowsSelectedLHActualContractionCore21
import HigherReconstruction.DiagonalShiftRowsSelectedLHActualHomotopyParity21
import HigherReconstruction.DiagonalShiftRowsSelectedLHActualUnaryBarParity21
import HigherReconstruction.DiagonalShiftRowsSelectedLHRelativeContractionDetect21

/-! The selected original homogeneous projector commutes with the
signed unary bar differential. Both orders on the raw Hom block vanish
by C.di and C.pd. Invoke the proved relative-core detector on this very
B1, this very H, and this very ip. No binary perturbation is preloaded. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
open ContactDescent.Small ContactDescent.Small.SelectedCells
open ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open DiagonalTower DiagonalClasses DiagonalEnriched
open Characteristic.Unfold
open scoped Classical TensorProduct

variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
  (S : ShiftRows D E T) (C : UnitSDR S)

local notation "ud" => unary (selectedLHUnaryDifferentialRows21 S)
local notation "up" => unary (selectedLHProjectorRows21 S C)
local notation "BD" => selectedLHBarB121 S
local notation "BH" => selectedLHBarHomotopy21 S C
local notation "BP" => expand (selectedLHProjectorRows21 S C)

theorem selectedLHProjectorUnary_comm21 : (ud).comp up = (up).comp ud := by
  apply HHBarMap.ext_letter
  intro a
  rcases a with ⟨⟨i,j⟩,n,a⟩
  have row (x : (Ch S i j).X n) :
      ud (up (encode S i j n x)) = up (ud (encode S i j n x)) := by
    rw [selectedLHProjectorUnary_at21, selectedLHUnaryDifferential_raw21,
      selectedLHUnaryDifferential_raw21, map_neg, selectedLHProjectorUnary_at21, C.di, C.pd]
    simp only [map_zero]
  simpa only [LinearMap.comp_apply, encode_atom] using row (B S i j n a)

theorem selectedLHProjectorBar_comm21 : (BD).comp BP = (BP).comp BD := by
  apply (corestrict_defect_iff (selectedLHProjectorRows21 S C) (g S) (g S)
    (selectedLHProjectorRows_grade21 S C) (selectedLHBarB1_odd21 S)
    (selectedLHBarB1_odd21 S)).mp
  have dk : corestrict.comp ((BD).comp BP) = ((ud).comp up).comp corestrict := by
    rw [← LinearMap.comp_assoc, selectedLHBarB1_core21, LinearMap.comp_assoc,
      selectedLHBarProjector_core21, ← LinearMap.comp_assoc]
  have kd : corestrict.comp ((BP).comp BD) = ((up).comp ud).comp corestrict := by
    rw [← LinearMap.comp_assoc, selectedLHBarProjector_core21, LinearMap.comp_assoc,
      selectedLHBarB1_core21, ← LinearMap.comp_assoc]
  rw [defect, LinearMap.comp_sub, dk, kd, selectedLHProjectorUnary_comm21, sub_self]

theorem selectedLHBarContraction21 : (BD).comp BH + (BH).comp BD = BP - LinearMap.id := by
  have K0 : BP (1 : Words k (Letter S)) = 1 := by
    simpa only [word_nil] using expand_empty (selectedLHProjectorRows21 S C)
  exact BarMarked.selectedBarContraction_of_core21
    (selectedLHBarB1_odd21 S) (selectedLHBarHomotopy_relative21 S C)
    (LinearMap.ext (Smith.twice (g S))) (selectedLHBarB1_parity21 S)
    (selectedLHBarHomotopy_parity21 S C) (selectedLHProjectorBar_comm21 S C)
    (expand_is_coalgebra (selectedLHProjectorRows21 S C)) K0
    (selectedLHContraction_core21 S C)

#print axioms selectedLHProjectorUnary_comm21
#print axioms selectedLHProjectorBar_comm21
#print axioms selectedLHBarContraction21
end HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
end
