import HigherReconstruction.DiagonalShiftRowsSelectedLHActualTensorSides21
import HigherReconstruction.HHBarSmithParity

/-! Square-zero of the actual selected relative homotopy. The cross
tensor terms vanish because K is the very same IP and P H = H I = 0;
the final cogenerator is exactly the native C.hh, not a normalization
axiom on the whole bar contraction. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
open ContactDescent.Small ContactDescent.Small.SelectedCells
open ContactDescent.Small.SelectedCells.FiniteTw
open DiagonalTower DiagonalClasses DiagonalEnriched
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped Classical TensorProduct

variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (C : UnitSDR S)

local notation "TP" => selectedLHTensorProjection21 S C
local notation "TI" => selectedLHTensorInclusion21 S C
local notation "TH" => selectedLHBarHomotopy21 S C
local notation "TK" => expand (selectedLHProjectorRows21 S C)
local notation "TS" => parity (k:=k) (g S)

theorem selectedLHTensorHH_zero21 : (TH).comp TH = 0 := by
  have kh : (TK).comp TH = 0 := by
    rw [← selectedLHTensorIP_sameProjector21, LinearMap.comp_assoc,
      selectedLHTensorPH_zero21, LinearMap.comp_zero]
  have hk : (TH).comp TK = 0 := by
    rw [← selectedLHTensorIP_sameProjector21, ← LinearMap.comp_assoc,
      selectedLHTensorHI_zero21, LinearMap.zero_comp]
  have kk : (TK).comp TK = TK := by
    rw [← selectedLHTensorIP_sameProjector21]
    calc
      ((TI).comp TP).comp ((TI).comp TP) =
          (TI).comp (((TP).comp TI).comp TP) := by simp only [LinearMap.comp_assoc]
      _ = (TI).comp TP := by
        rw [selectedLHTensorProjection_inclusion21, LinearMap.id_comp]
  have ss : (TS).comp TS = LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact Characteristic.Unfold.Smith.twice (g S) x
  let t : Biwords k (Letter S) →ₗ[k] Biwords k (Letter S) :=
    TensorProduct.map TH TK + TensorProduct.map TS TH
  have w : deconcat.comp TH = t.comp deconcat := selectedLHBarHomotopy_relative21 S C
  have t₂ : t.comp t = TensorProduct.map ((TH).comp TH) TK +
      TensorProduct.map LinearMap.id ((TH).comp TH) := by
    simp only [t, LinearMap.add_comp, LinearMap.comp_add, ← TensorProduct.map_comp,
      kk, kh, hk, ss, TensorProduct.map_zero_left, TensorProduct.map_zero_right, zero_add, add_zero]
  have rel : Relative TK LinearMap.id ((TH).comp TH) := by
    unfold Relative
    rw [← LinearMap.comp_assoc, w, LinearMap.comp_assoc, w, ← LinearMap.comp_assoc, t₂]
  have k₀ : TK 1 = 1 := by
    simpa only [word_nil] using expand_empty (selectedLHProjectorRows21 S C)
  apply rel.detect k₀ rfl
  rw [← LinearMap.comp_assoc, selectedLHBarHomotopy_unaryCore21, LinearMap.comp_assoc,
    selectedLHBarHomotopy_unaryCore21, ← LinearMap.comp_assoc, selectedLHNativeUnaryHH21,
    LinearMap.zero_comp]

#print axioms selectedLHTensorHH_zero21
end HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
end
