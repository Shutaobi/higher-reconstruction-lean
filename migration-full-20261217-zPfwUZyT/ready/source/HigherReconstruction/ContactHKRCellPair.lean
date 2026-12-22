import HigherReconstruction.ContactHKRSymmetrizedAxes
import HigherReconstruction.DiagonalNormalCell

/-! The divided normalized words pair diagonally with actual averaged axis
cochains, on the same cells (including the repeated odd-coordinate colors).
The diagonal value is a period unit, not a factorial or a dimension count. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR
open Finset
open HigherReconstruction.ContactFormal.BarAdjacent
open HigherReconstruction.ContactFormal.NormalizedBar
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Small
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial

variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]

theorem cell_distinct_has_no_permutation {n : ℕ} {m t : Cell I n}
    (h : m ≠ t) (e : Equiv.Perm (Fin n)) :
    m.word ≠ t.word ∘ e := by
  intro E
  apply h
  apply Cell.ext
  funext c
  rw [← m.card,← t.card,E,countColor_rename]

omit [CharZero k] in
theorem cell_axis_product {n : ℕ} (m : Cell I n) :
    diagonalValue (axisValue (k:=k)) m.word =
      axis k (none : Option I) ^ m.count none := by
  have h : (List.ofFn m.word).count none = m.count none := by
    rw [← m.card, List.ofFn_eq_map,List.count,List.countP_map,List.countP_eq_length_filter,
      countColor, ← List.toFinset_card_of_nodup (List.Nodup.filter _ (List.nodup_finRange n))]
    congr 1
    ext j
    simp
  rw [← h]
  simpa only [List.map_ofFn,Function.comp_def,diagonalValue] using
    (list_axis_product (k:=k) (List.ofFn m.word))

theorem cell_average_pair (P : Palette k I) {n : ℕ} (m t : Cell I n) :
    averageAxis P m.word (divided t.word (axis k)) =
      if m = t then axis k (none : Option I) ^ m.count none else 0 := by
  classical
  split_ifs with h
  · subst t
    rw [averageAxis_self,cell_axis_product]
  · exact averageAxis_other P m.word t.word (cell_distinct_has_no_permutation h)

#print axioms cell_axis_product
#print axioms cell_average_pair
end HigherReconstruction.ContactFormal.HKR
