import HigherReconstruction.DiagonalShiftRowsSelectedLHActualPerturbedChain21
import HigherReconstruction.DiagonalShiftRowsSelectedLHActualPerturbedCoalgebra21
import HigherReconstruction.DiagonalShiftRowsSelectedLHActualTensorIncidence21

/-! Recover the original signed insertion of the literal D'=AδI. Its
relative coderivation identity is pulled from the actual raw B₁+δ
through A and I. The right parity is identified at precisely AσI,
using the exact I intertwiner and AI=id, not a presumed global A
grading or a different transferred object. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
open ContactDescent.Small ContactDescent.Small.SelectedCells
open ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open DiagonalTower DiagonalClasses DiagonalEnriched
open scoped Classical TensorProduct

variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (C : UnitSDR S)

theorem selectedLHActualTransferredD_relative21 :
    Odd S.labels.degree (selectedLHTransferredBarD21 S C) := by
  let W := Words k (Letter S)
  let V := Words k S.labels.Label
  let A : W →ₗ[k] V := selectedLHPerturbedProjection21 S C
  let I : V →ₗ[k] W := selectedLHTensorInclusion21 S C
  let B : W →ₗ[k] W := selectedLHBarB121 S + selectedLHBinaryPerturbation21 S
  let σ : W →ₗ[k] W := parity (g S)
  let τ : V →ₗ[k] V := parity S.labels.degree
  let T : V →ₗ[k] V := selectedLHTransferredBarD21 S C
  have ai : A.comp I = LinearMap.id := selectedLHPerturbedProjection_inclusion21 S C
  have chain : A.comp B = T.comp A := selectedLHPerturbedProjection_chain21 S C
  have iSign : σ.comp I = I.comp τ := selectedLHTensorInclusion_parity21 S C
  have q : (A.comp σ).comp I = τ := by
    rw [LinearMap.comp_assoc, iSign, ← LinearMap.comp_assoc, ai, LinearMap.id_comp]
  have t : (A.comp B).comp I = T := by
    rw [chain, LinearMap.comp_assoc, ai, LinearMap.comp_id]
  have cI : deconcat.comp I = (TensorProduct.map I I).comp deconcat :=
    selectedLHTensorInclusion_coal21 S C
  have cA : deconcat.comp A = (TensorProduct.map A A).comp deconcat :=
    selectedLHPerturbedProjection_coal21 S C
  have oB : Odd (g S) B := by
    change Odd (g S) (selectedLHBarB121 S + selectedLHBinaryPerturbation21 S)
    rw [selectedLHBarB1_add_binary21]
    exact insertion_odd (g S) (-(raw S))
  have dB : deconcat.comp B =
      (TensorProduct.map B LinearMap.id + TensorProduct.map σ B).comp deconcat := oB
  have post : Relative A (A.comp σ) (A.comp B) := by
    unfold Relative
    rw [← LinearMap.comp_assoc, cA, LinearMap.comp_assoc, dB]
    simp only [← LinearMap.comp_assoc, LinearMap.comp_add, ← TensorProduct.map_comp,
      LinearMap.comp_id]
  have both : Relative (A.comp I) ((A.comp σ).comp I) ((A.comp B).comp I) := by
    unfold Relative at post ⊢
    rw [← LinearMap.comp_assoc, post, LinearMap.comp_assoc, cI, ← LinearMap.comp_assoc,
      LinearMap.add_comp, ← TensorProduct.map_comp, ← TensorProduct.map_comp]
  rw [ai, q, t] at both
  exact both

theorem selectedLHActualTransferredD_insert21 :
    selectedLHTransferredBarD21 S C =
      insertionBar S.labels.degree (-(selectedLHOperationTaylor21 S C)) := by
  have e : corestrict.comp (selectedLHTransferredBarD21 S C) =
      corestrict.comp (insertionBar S.labels.degree (-(selectedLHOperationTaylor21 S C))) := by
    rw [BarNormalizedDefect.corestrict_insertion]
    apply HHBarMap.ext_word
    intro w
    simp only [LinearMap.comp_apply, taylor_word, Pi.neg_apply,
      selectedLHOperationTaylor21, neg_neg]
    cases w with
    | nil =>
        have emptyInclusion : selectedLHTensorInclusion21 S C
            (word ([] : List S.labels.Label)) = word ([] : List (Letter S)) := by
          change BarTriangular.diagonal (selectedLHCohomologyInclusionUnary21 S C) 1 = 1
          exact map_one _
        have emptyBinary : selectedLHBinaryPerturbation21 S
            (word ([] : List (Letter S))) = 0 := by
          have noSites : insertionSites ([] : List (Letter S)) = [] := rfl
          rw [selectedLHBinaryPerturbation21, insertionBar_word, noSites, List.map_nil, List.sum_nil]
        change corestrict (selectedLHPerturbedProjection21 S C
          (selectedLHBinaryPerturbation21 S
            (selectedLHTensorInclusion21 S C (word ([] : List S.labels.Label))))) = 0
        rw [emptyInclusion, emptyBinary, map_zero, map_zero]
    | cons a w => rfl
  exact (selectedLHActualTransferredD_relative21 S C).ext
    (insertion_odd S.labels.degree (-(selectedLHOperationTaylor21 S C)))
    rfl (parity_one S.labels.degree) e

/-- Literal projected chain law for the original signed cores. Passing
from these cores to the frozen Feed is a separate same-row read. -/
theorem selectedLHActualCoreRowsChain21 (w : List (Letter S)) :
    taylor (selectedLHProjectionTaylor21 S C) (insertionBar (g S) (-(raw S)) (word w)) =
      taylor (-(selectedLHOperationTaylor21 S C))
        (expand (selectedLHProjectionTaylor21 S C) (word w)) := by
  have e := selectedLHPerturbedProjection_chain21 S C
  rw [selectedLHBarB1_add_binary21, ← selectedLHPerturbedProjection_expand21 S C,
    selectedLHActualTransferredD_insert21 S C] at e
  have p := congrArg
    (fun f : Words k (Letter S) →ₗ[k] Words k S.labels.Label => corestrict (f (word w))) e
  change corestrict (expand (selectedLHProjectionTaylor21 S C)
      (insertionBar (g S) (-(raw S)) (word w))) =
    corestrict (insertionBar S.labels.degree (-(selectedLHOperationTaylor21 S C))
      (expand (selectedLHProjectionTaylor21 S C) (word w))) at p
  have left := LinearMap.congr_fun (corestrict_expand (selectedLHProjectionTaylor21 S C))
    (insertionBar (g S) (-(raw S)) (word w))
  have right := LinearMap.congr_fun
    (BarNormalizedDefect.corestrict_insertion S.labels.degree (-(selectedLHOperationTaylor21 S C)))
    (expand (selectedLHProjectionTaylor21 S C) (word w))
  exact left.symm.trans (p.trans right)

#print axioms selectedLHActualTransferredD_relative21
#print axioms selectedLHActualTransferredD_insert21
#print axioms selectedLHActualCoreRowsChain21
end HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
end
