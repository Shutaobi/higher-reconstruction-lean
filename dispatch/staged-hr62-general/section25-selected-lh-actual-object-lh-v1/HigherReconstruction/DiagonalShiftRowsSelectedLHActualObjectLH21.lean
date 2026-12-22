import HigherReconstruction.DiagonalShiftRowsSelectedLHActualFeedWordRead21
import HigherReconstruction.DiagonalShiftRowsSelectedLHActualFeedUnitFields21
import HigherReconstruction.DiagonalShiftRowsSelectedLHActualSignedRawPath21
import HigherReconstruction.DiagonalShiftRowsSelectedLHActualTransferredInsertion21

/-! Consume the actual original square and perturbed chain law in the
frozen ObjectLH fields. Only literal composable rows are compared.
The operation and the projection are the higher coefficients of the
same chosen original SDR, re-read over the same ShiftRows.place map. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
open ContactDescent.Small ContactDescent.Small.SelectedCells
open ContactDescent.Small.SelectedCells.FiniteTw
open DiagonalTower DiagonalClasses DiagonalEnriched
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped Classical TensorProduct

variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (C : UnitSDR S)

theorem selectedLHActualOperationFeed_signedSquare21 {i j : Slot.{0}} {w : List S.labels.Label}
    (p : S.matrixIncidence.Path i j w) :
    taylor (-(operation S (selectedLHActualOperationFeed21 S C)))
      (insertionBar S.labels.degree (-(operation S (selectedLHActualOperationFeed21 S C)))
        (word w)) = 0 := by
  let T := selectedLHTransferredBarD21 S C
  have hT : T (word w) ∈ Supported k (S.matrixIncidence.Path i j) :=
    supported_imp (selectedLHActualTransferredBarD_incidenceGrade21 S C p) (fun _ h => h.1)
  rw [selectedLHActualOperationFeed_negInsertOn21 S C p, ← selectedLHActualTransferredD_insert21 S C]
  rw [selectedLHActualOperationFeed_negTaylorOnSupport21 S C hT]
  have e := LinearMap.congr_fun
    (BarNormalizedDefect.corestrict_insertion S.labels.degree (-(selectedLHOperationTaylor21 S C)))
    (T (word w))
  rw [← selectedLHActualTransferredD_insert21 S C] at e
  change corestrict (T (T (word w))) =
    taylor (-(selectedLHOperationTaylor21 S C)) (T (word w)) at e
  have z := LinearMap.congr_fun (selectedLHTransferredBarD_square21 S C) (word w)
  change T (T (word w)) = 0 at z
  change taylor (-(selectedLHOperationTaylor21 S C)) (T (word w)) = 0
  rw [← e, z, map_zero]

theorem selectedLHActualFeed_signedRows21 :
    Composable.Rows (inc S) (g S) (-(raw S))
      (-(operation S (selectedLHActualOperationFeed21 S C)))
      (transferRows S (selectedLHActualProjectFeed21 S C)) := by
  intro i j w p _
  have hA : expand (selectedLHProjectionTaylor21 S C) (word w) ∈
      Supported k (S.matrixIncidence.Path i j) := by
    rw [selectedLHPerturbedProjection_expand21 S C]
    exact supported_imp (selectedLHActualPerturbedProjection_incidenceGrade21 S C p) (fun _ h => h.1)
  calc
    taylor (transferRows S (selectedLHActualProjectFeed21 S C))
        (insertionBar (g S) (-(raw S)) (word w)) =
      taylor (selectedLHProjectionTaylor21 S C)
        (insertionBar (g S) (-(raw S)) (word w)) :=
      selectedLHActualProjectFeed_taylorOnSupport21 S C (selectedLHOriginalSignedRawBar_path21 S p)
    _ = taylor (-(selectedLHOperationTaylor21 S C))
        (expand (selectedLHProjectionTaylor21 S C) (word w)) :=
      selectedLHActualCoreRowsChain21 S C w
    _ = taylor (-(operation S (selectedLHActualOperationFeed21 S C)))
        (expand (selectedLHProjectionTaylor21 S C) (word w)) :=
      (selectedLHActualOperationFeed_negTaylorOnSupport21 S C hA).symm
    _ = taylor (-(operation S (selectedLHActualOperationFeed21 S C)))
        (expand (transferRows S (selectedLHActualProjectFeed21 S C)) (word w)) :=
      congrArg (fun x : Words k S.labels.Label =>
        taylor (-(operation S (selectedLHActualOperationFeed21 S C))) x)
        (selectedLHActualProjectFeed_expandOn21 S C p).symm

theorem selectedLHActualObjectLH21 : ObjectLH S := by
  intro sdr
  refine ⟨selectedLHActualOperationFeed21 S sdr, selectedLHActualProjectFeed21 S sdr,
    selectedLHActualOperationFeed_singleZero21 S sdr,
    selectedLHActualOperationFeed_unitExceptTwo21 S sdr,
    ?_, selectedLHActualFeed_signedRows21 S sdr,
    selectedLHActualProjectFeed_higherUnitZero21 S sdr,
    selectedLHActualProjectFeed_single21 S sdr⟩
  intro i j w p _
  exact selectedLHActualOperationFeed_signedSquare21 S sdr p

#print axioms selectedLHActualOperationFeed_signedSquare21
#print axioms selectedLHActualFeed_signedRows21
#print axioms selectedLHActualObjectLH21
end HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
end
