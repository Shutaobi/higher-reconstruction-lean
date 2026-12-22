import HigherReconstruction.DiagonalShiftRowsSelectedLHNativeNegComposition21
import HigherReconstruction.DiagonalShiftRowsSelectedLHActualBinaryPerturbation21

/-! Integer degree +1 of the actual original binary perturbation used in
δH and AδI. Use the checked same mixed multiplication and then the
frozen suspension packing theorem. Associativity, Leibniz and full B²
are not needed for this independent degree input. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
open ContactDescent.Small ContactDescent.Small.SelectedCells
open ContactDescent.Small.SelectedCells.FiniteTw
open DiagonalTower DiagonalClasses DiagonalEnriched
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped Classical TensorProduct

variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T)

private theorem selectedLHActualBinaryRowsIntegerGrade21 :
    Characteristic.ArrayGraded (g S) 1 (selectedLHBinaryPerturbationRows21 S) := by
  intro w c hc
  match w with
  | [] => simp [selectedLHBinaryPerturbationRows21] at hc
  | [a] => simp [selectedLHBinaryPerturbationRows21] at hc
  | [a,b] =>
      change c ∈ (-(raw S [a,b])).support at hc
      rw [selectedLHNegComposition_signed21 S] at hc
      have ht := Finsupp.support_smul hc
      rw [selectedLHNegComposition21, Rectifier.pair_single] at ht
      rcases a with ⟨⟨i,j⟩,p,a⟩
      rcases b with ⟨⟨l,t⟩,q,b⟩
      by_cases e : l = j
      · subst l
        rw [selectedLHNegCompositionRows21, dif_pos rfl, Finsupp.support_neg] at ht
        have r := (encode_typed S i t (p+q) (D.dg.m rfl (B S i j p a) (B S j t q b)) c ht).2
        change g S c = ((p-1) + ((q-1) + 0)) + 1
        omega
      · simp [selectedLHNegCompositionRows21, e] at ht
  | a::b::c::w => simp [selectedLHBinaryPerturbationRows21] at hc

theorem selectedLHActualBinaryForm21 :
    Characteristic.Form (g S) 1 (selectedLHBinaryPerturbation21 S) := by
  let d : List (Letter S) → Letters k (Letter S) := selectedLHBinaryPerturbationRows21 S
  have rel : Relative LinearMap.id (Characteristic.signOp (g S) 1)
      (insertionBar (g S) d) := by
    rw [Characteristic.signOp, show (fun a => 1 * g S a) = g S by funext a; rw [one_mul]]
    exact insertion_odd (g S) d
  have e : Characteristic.pack (g S) 1 d = insertionBar (g S) d := by
    apply Relative.ext (Characteristic.pack_relative _ _ _) rel rfl
      (Characteristic.signOp_one _ _)
    apply HHBarMap.ext_word
    intro w
    have cp := congrFun (Characteristic.pack_read (g S) 1 d) w
    change corestrict (Characteristic.pack (g S) 1 d (word w)) = d w at cp
    have ci := LinearMap.congr_fun (BarNormalizedDefect.corestrict_insertion (g S) d) (word w)
    change corestrict (insertionBar (g S) d (word w)) = taylor d (word w) at ci
    change corestrict (Characteristic.pack (g S) 1 d (word w)) =
      corestrict (insertionBar (g S) d (word w))
    rw [cp, ci, taylor_word]
    cases w with
    | nil => rfl
    | cons a w => rfl
  change Characteristic.Form (g S) 1 (insertionBar (g S) d)
  rw [← e]
  exact Characteristic.pack_form (selectedLHActualBinaryRowsIntegerGrade21 S)

#print axioms selectedLHActualBinaryForm21
end HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
end
