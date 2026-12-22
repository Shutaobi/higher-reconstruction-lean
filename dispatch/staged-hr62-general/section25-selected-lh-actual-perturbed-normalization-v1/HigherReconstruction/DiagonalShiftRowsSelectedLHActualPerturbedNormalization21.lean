import HigherReconstruction.DiagonalShiftRowsSelectedLHActualTensorHomotopySquare21
import HigherReconstruction.DiagonalShiftRowsSelectedLHActualPerturbationFixedPoint21

/-! The normalized sides of the actual perturbed projection used in its
coalgebra and chain defects. All three follow from the checked finite
fixed point and the exact original, not transferred, side relations. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
open ContactDescent.Small ContactDescent.Small.SelectedCells
open ContactDescent.Small.SelectedCells.FiniteTw
open DiagonalTower DiagonalClasses DiagonalEnriched
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped Classical TensorProduct

variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (C : UnitSDR S)

local notation "PA" => selectedLHPerturbedProjection21 S C
local notation "TP" => selectedLHTensorProjection21 S C
local notation "TI" => selectedLHTensorInclusion21 S C
local notation "TH" => selectedLHBarHomotopy21 S C
local notation "TK" => expand (selectedLHProjectorRows21 S C)

theorem selectedLHPerturbedProjection_homotopyZero21 : (PA).comp TH = 0 := by
  rw [selectedLHPerturbedProjection_fixedPoint21 S C, LinearMap.add_comp,
    selectedLHTensorPH_zero21, LinearMap.comp_assoc, selectedLHProjectPerturbationStep21,
    LinearMap.comp_assoc, selectedLHTensorHH_zero21, LinearMap.comp_zero,
    LinearMap.comp_zero, zero_add]

theorem selectedLHPerturbedProjection_inclusion21 : (PA).comp TI = LinearMap.id := by
  rw [selectedLHPerturbedProjection_fixedPoint21 S C, LinearMap.add_comp,
    selectedLHTensorProjection_inclusion21, LinearMap.comp_assoc, selectedLHProjectPerturbationStep21,
    LinearMap.comp_assoc, selectedLHTensorHI_zero21, LinearMap.comp_zero,
    LinearMap.comp_zero, add_zero]

theorem selectedLHPerturbedProjection_oldProjector21 : (PA).comp TK = TP := by
  rw [← selectedLHTensorIP_sameProjector21, ← LinearMap.comp_assoc,
    selectedLHPerturbedProjection_inclusion21, LinearMap.id_comp]

#print axioms selectedLHPerturbedProjection_homotopyZero21
#print axioms selectedLHPerturbedProjection_inclusion21
#print axioms selectedLHPerturbedProjection_oldProjector21
end HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
end
