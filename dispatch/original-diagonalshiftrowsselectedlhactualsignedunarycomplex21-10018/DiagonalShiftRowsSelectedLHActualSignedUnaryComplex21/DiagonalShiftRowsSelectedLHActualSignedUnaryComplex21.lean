import HigherReconstruction.DiagonalShiftRowsSelectedLHActualTensorSides21
import HigherReconstruction.DiagonalShiftRowsSelectedLHActualUnaryBarParity21
import HigherReconstruction.HHBarSmithProject

/-! The signed unary differential of the actual selected Hom table, its
annihilation by the same tensor quotient, and the literal unary value on
cycle classes of the perturbed Taylor map. No assertion of the fully
perturbed chain law is made here. -/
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

private theorem selectedLHActualUnaryDD21 :
    (unary (selectedLHUnaryDifferentialRows21 S)).comp
      (unary (selectedLHUnaryDifferentialRows21 S)) = 0 := by
  apply HHBarMap.ext_letter
  intro a
  rcases a with ⟨⟨i,j⟩,n,a⟩
  have h (x : (Ch S i j).X n) :
      unary (selectedLHUnaryDifferentialRows21 S)
        (unary (selectedLHUnaryDifferentialRows21 S) (encode S i j n x)) = 0 := by
    rw [selectedLHUnaryDifferential_raw21, map_neg, selectedLHUnaryDifferential_raw21,
      neg_neg, (Ch S i j).dd, ← linear_apply, map_zero]
  simpa only [LinearMap.comp_apply, LinearMap.zero_apply, encode_atom] using h (B S i j n a)

theorem selectedLHActualBarB1Square21 :
    (selectedLHBarB121 S).comp (selectedLHBarB121 S) = 0 := by
  have hp : Parity (g S) (g S) 1 (selectedLHUnaryDifferentialRows21 S) := by
    intro w a ha
    exact congrArg (fun t : ℤ => t % 2) (selectedLHUnaryDifferentialRows_grade21 S w a ha)
  have rel : Relative LinearMap.id LinearMap.id
      ((selectedLHBarB121 S).comp (selectedLHBarB121 S)) := Smith.square_relative hp
  apply rel.detect rfl rfl
  rw [← LinearMap.comp_assoc, selectedLHBarB1_core21, LinearMap.comp_assoc,
    selectedLHBarB1_core21, ← LinearMap.comp_assoc, selectedLHActualUnaryDD21, LinearMap.zero_comp]

theorem selectedLHTensorProjection_barB1Zero21 :
    (selectedLHTensorProjection21 S C).comp (selectedLHBarB121 S) = 0 := by
  let P : Words k (Letter S) →ₗ[k] Words k S.labels.Label := selectedLHTensorProjection21 S C
  let b : Words k (Letter S) →ₗ[k] Words k (Letter S) := selectedLHBarB121 S
  let σ : Words k (Letter S) →ₗ[k] Words k (Letter S) := parity (g S)
  have hb : deconcat.comp b =
      (TensorProduct.map b LinearMap.id + TensorProduct.map σ b).comp deconcat :=
    selectedLHBarB1_odd21 S
  have hc : deconcat.comp P = (TensorProduct.map P P).comp deconcat :=
    selectedLHTensorProjection_coal21 S C
  have r : Relative P (P.comp σ) (P.comp b) := by
    unfold Relative
    rw [← LinearMap.comp_assoc, hc, LinearMap.comp_assoc, hb]
    simp only [← LinearMap.comp_assoc, LinearMap.comp_add, ← TensorProduct.map_comp,
      LinearMap.comp_id]
  refine r.detect (selectedLHTensorProjection_one21 S C) ?_ ?_
  · change P (parity (g S) 1) = 1
    rw [parity_one]
    exact selectedLHTensorProjection_one21 S C
  · have p : corestrict.comp P = (selectedUnitSDRUnary21 S C).comp corestrict :=
      corestrict_diagonal _
    have z : (selectedUnitSDRUnary21 S C).comp (unary (selectedLHUnaryDifferentialRows21 S)) = 0 := by
      apply HHBarMap.ext_letter
      intro a
      rw [LinearMap.comp_apply, unary_single, LinearMap.zero_apply]
      exact selectedUnitSDRUnary_negRaw21 S C a
    have e : corestrict.comp b = (unary (selectedLHUnaryDifferentialRows21 S)).comp corestrict :=
      selectedLHBarB1_core21 S
    rw [← LinearMap.comp_assoc, p, LinearMap.comp_assoc, e, ← LinearMap.comp_assoc, z,
      LinearMap.zero_comp]

theorem selectedLHActualProjectionTaylor_cycleClass21 (i j : Slot.{0}) (n : ℤ)
    (z : cycles (Ch S i j) n) :
    unary (selectedLHProjectionTaylor21 S C) (encode S i j n z.val) =
      S.row i j n (DiagonalClasses.cls (Ch S i j) n z) := by
  have e : unary (selectedLHProjectionTaylor21 S C) = selectedUnitSDRUnary21 S C := by
    apply HHBarMap.ext_letter
    intro a
    rcases a with ⟨⟨x,y⟩,m,a⟩
    change unary (selectedLHProjectionTaylor21 S C) (Finsupp.single (pos S x y m a) 1) =
      selectedUnitSDRUnary21 S C (Finsupp.single (pos S x y m a) 1)
    rw [unary_single, selectedLHProjectionTaylor_single21, ← encode_atom, selectedUnitSDRUnary_at21]
  rw [e, selectedUnitSDRUnary_originalQuotient21]

#print axioms selectedLHActualBarB1Square21
#print axioms selectedLHTensorProjection_barB1Zero21
#print axioms selectedLHActualProjectionTaylor_cycleClass21
end HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
end
