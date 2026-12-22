import HigherReconstruction.DiagonalShiftRowsSelectedLHActualPerturbedNormalization21
import HigherReconstruction.DiagonalShiftRowsSelectedLHActualHomotopyParity21

/-! Coalgebra law of the actual selected, perturbed projection. The
coproduct of δH has two cross terms and they vanish after applying the
very same A on each side, by AH=0 and the original H-parity relation.
The remaining coalgebra defect contracts using actual length lowering. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
open ContactDescent.Small ContactDescent.Small.SelectedCells
open ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open DiagonalTower DiagonalClasses DiagonalEnriched
open scoped Classical TensorProduct

variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (C : UnitSDR S)

theorem selectedLHPerturbedProjection_coal21 : Coal (selectedLHPerturbedProjection21 S C) := by
  let W := Words k (Letter S)
  let V := Words k S.labels.Label
  let A : W →ₗ[k] V := selectedLHPerturbedProjection21 S C
  let P : W →ₗ[k] V := selectedLHTensorProjection21 S C
  let N : W →ₗ[k] W := selectedLHProjectPerturbationStep21 S C
  let d : W →ₗ[k] W := selectedLHBinaryPerturbation21 S
  let H : W →ₗ[k] W := selectedLHBarHomotopy21 S C
  let K : W →ₗ[k] W := expand (selectedLHProjectorRows21 S C)
  let σ : W →ₗ[k] W := parity (g S)
  let U : Biwords k (Letter S) →ₗ[k] Biwords k (Letter S) :=
    TensorProduct.map d LinearMap.id + TensorProduct.map σ d
  let T : Biwords k (Letter S) →ₗ[k] Biwords k (Letter S) :=
    TensorProduct.map H K + TensorProduct.map σ H
  have hd : deconcat.comp d = U.comp deconcat :=
    insertion_odd (g S) (selectedLHBinaryPerturbationRows21 S)
  have hh : deconcat.comp H = T.comp deconcat := selectedLHBarHomotopy_relative21 S C
  have nb : N = d.comp H := rfl
  have hn : deconcat.comp N = (U.comp T).comp deconcat := by
    rw [nb, ← LinearMap.comp_assoc, hd, LinearMap.comp_assoc, hh, ← LinearMap.comp_assoc]
  have hA : A = P + A.comp N := selectedLHPerturbedProjection_fixedPoint21 S C
  have aH : A.comp H = 0 := selectedLHPerturbedProjection_homotopyZero21 S C
  have aK : A.comp K = P := selectedLHPerturbedProjection_oldProjector21 S C
  have sH : σ.comp H = -(H.comp σ) := selectedLHBarHomotopy_parity21 S C
  have asH : A.comp (σ.comp H) = 0 := by
    rw [sH, LinearMap.comp_neg, ← LinearMap.comp_assoc, aH, LinearMap.zero_comp, neg_zero]
  have ss : σ.comp σ = LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact Characteristic.Unfold.Smith.twice (g S) x
  have calcNT : (TensorProduct.map A A).comp (U.comp T) =
      TensorProduct.map (A.comp N) P + TensorProduct.map A (A.comp N) := by
    rw [nb]
    simp only [U, T, LinearMap.add_comp, LinearMap.comp_add, ← TensorProduct.map_comp,
      LinearMap.id_comp, LinearMap.comp_id, ss, aK, aH, asH, TensorProduct.map_zero_left,
      TensorProduct.map_zero_right, add_zero, zero_add]
  let L : W →ₗ[k] Biwords k S.labels.Label := deconcat.comp A
  let Q : W →ₗ[k] Biwords k S.labels.Label := (TensorProduct.map A A).comp deconcat
  let B : W →ₗ[k] Biwords k S.labels.Label := deconcat.comp P
  have fixL : L = B + L.comp N := by
    calc
      L = deconcat.comp (P + A.comp N) := congrArg (fun x => deconcat.comp x) hA
      _ = B + L.comp N := by rw [LinearMap.comp_add, ← LinearMap.comp_assoc]
  have stepQ : Q.comp N =
      (TensorProduct.map (A.comp N) P + TensorProduct.map A (A.comp N)).comp deconcat := by
    change ((TensorProduct.map A A).comp deconcat).comp N = _
    rw [LinearMap.comp_assoc, hn, ← LinearMap.comp_assoc, calcNT]
  have hp : deconcat.comp P = (TensorProduct.map P P).comp deconcat :=
    selectedLHTensorProjection_coal21 S C
  have fixT : TensorProduct.map P P +
      (TensorProduct.map (A.comp N) P + TensorProduct.map A (A.comp N)) = TensorProduct.map A A := by
    apply TensorProduct.ext'
    intro x y
    have hx := LinearMap.congr_fun hA x
    have hy := LinearMap.congr_fun hA y
    change A x = P x + A (N x) at hx
    change A y = P y + A (N y) at hy
    simp only [LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.comp_apply]
    calc
      P x ⊗ₜ[k] P y + (A (N x) ⊗ₜ[k] P y + A x ⊗ₜ[k] A (N y)) =
          (P x + A (N x)) ⊗ₜ[k] P y + A x ⊗ₜ[k] A (N y) := by
            rw [TensorProduct.add_tmul, add_assoc]
      _ = A x ⊗ₜ[k] A y := by rw [← hx, ← TensorProduct.tmul_add, ← hy]
  have fixQ : Q = B + Q.comp N := by
    change (TensorProduct.map A A).comp deconcat = deconcat.comp P + Q.comp N
    rw [hp, stepQ, ← LinearMap.add_comp, fixT]
  have cancel : L - Q = (L - Q).comp N := by
    calc
      L - Q = (B + L.comp N) - (B + Q.comp N) := congrArg₂ (· - ·) fixL fixQ
      _ = L.comp N - Q.comp N := by abel
      _ = (L - Q).comp N := (LinearMap.sub_comp _ _ _).symm
  exact sub_eq_zero.mp (selectedLHProjectPerturbation_eq_zero21 S C (L-Q) cancel)

theorem selectedLHPerturbedProjection_one21 :
    selectedLHPerturbedProjection21 S C 1 = 1 := by
  have h : selectedLHBarHomotopy21 S C 1 = 0 := BarMarked.marked_one _ _ _
  have n : selectedLHProjectPerturbationStep21 S C 1 = 0 := by
    rw [selectedLHProjectPerturbationStep21, LinearMap.comp_apply, h, map_zero]
  have e := LinearMap.congr_fun (selectedLHPerturbedProjection_fixedPoint21 S C)
    (1 : Words k (Letter S))
  rw [LinearMap.add_apply, LinearMap.comp_apply, n, map_zero, add_zero,
    selectedLHTensorProjection_one21] at e
  exact e

theorem selectedLHPerturbedProjection_expand21 :
    expand (selectedLHProjectionTaylor21 S C) = selectedLHPerturbedProjection21 S C := by
  have p : expand (selectedLHProjectionTaylor21 S C) (1 : Words k (Letter S)) = 1 := by
    simpa only [word_nil] using expand_empty (selectedLHProjectionTaylor21 S C)
  apply Characteristic.Unfold.coal_eq (expand_is_coalgebra _)
    (selectedLHPerturbedProjection_coal21 S C) p (selectedLHPerturbedProjection_one21 S C)
  intro w
  have e := LinearMap.congr_fun (corestrict_expand (selectedLHProjectionTaylor21 S C)) (word w)
  rw [LinearMap.comp_apply, taylor_word] at e
  cases w with
  | nil =>
      have zeroOne : corestrict (1 : Words k S.labels.Label) = 0 :=
        corestrict_word ([] : List S.labels.Label)
      have out : corestrict (selectedLHPerturbedProjection21 S C
          (word ([] : List (Letter S)))) = 0 := by
        rw [word_nil, selectedLHPerturbedProjection_one21, zeroOne]
      exact e.trans out.symm
  | cons a w =>
      change corestrict (expand (selectedLHProjectionTaylor21 S C) (word (a :: w))) =
        selectedLHProjectionTaylor21 S C (a :: w)
      exact e

#print axioms selectedLHPerturbedProjection_coal21
#print axioms selectedLHPerturbedProjection_one21
#print axioms selectedLHPerturbedProjection_expand21
end HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
end
