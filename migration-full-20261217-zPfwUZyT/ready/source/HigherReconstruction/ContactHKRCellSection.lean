import HigherReconstruction.ContactHKRCellPair
import HigherReconstruction.DiagonalNormalSmallExact

/-! A section on literal finite cell arrays, using the genuine normalized
bar words. This is a coefficient calculation, not yet the cocycle theorem
or a statement about higher Taylor maps. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR
open Finset
open HigherReconstruction.ContactFormal.BarAdjacent
open HigherReconstruction.ContactFormal.NormalizedBar
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Small
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial

variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
private theorem cell_le {n : ℕ} (m : Cell I n) (c : Option I) : m.count c ≤ n := by
  classical
  calc
    m.count c ≤ ∑ q, m.count q :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
    _ = n := m.size

def cellFintype (I : Type) [Fintype I] (n : ℕ) : Fintype (Cell I n) := by
  classical
  exact Fintype.ofInjective (fun m c => (⟨m.count c, Nat.lt_succ_of_le (cell_le m c)⟩ : Fin (n+1)))
    (fun _ _ h => Cell.ext (funext fun c => congrArg Fin.val (congrFun h c)))

omit [CharZero k] in
theorem cell_inverse_period {n : ℕ} (m : Cell I n) :
    coordU k I (- (m.count none : ℤ)) * axis k (none : Option I) ^ (m.count none) = 1 := by
  rcases (show m.count none = 0 ∨ m.count none = 1 by have := m.once; omega) with h | h
  · rw [h,Nat.cast_zero,neg_zero,pow_zero,mul_one,coordU_zero]
  · rw [h,Nat.cast_one,pow_one]
    exact coordU_inv

def cellAxisSection (P : Palette k I) {n : ℕ} (a : Cell I n → Exterior k I) :
    Word k (Exterior k I) n →ₗ[k] Exterior k I :=
  letI := cellFintype I n
  ∑ m : Cell I n, (LinearMap.mulLeft k (a m * coordU k I (- (m.count none : ℤ)))).comp
    (averageAxis P m.word)

theorem cell_axis_section_at (P : Palette k I) {n : ℕ} (a : Cell I n → Exterior k I)
    (t : Cell I n) : cellAxisSection P a (divided t.word (axis k)) = a t := by
  classical
  letI := cellFintype I n
  rw [cellAxisSection,LinearMap.sum_apply,Finset.sum_eq_single t]
  · rw [LinearMap.comp_apply,LinearMap.mulLeft_apply,cell_average_pair,if_pos rfl,mul_assoc,
      cell_inverse_period,mul_one]
  · intro m _ h
    rw [LinearMap.comp_apply,LinearMap.mulLeft_apply,cell_average_pair,if_neg h,mul_zero]
  · intro h
    exact False.elim (h (mem_univ t))

#print axioms cell_inverse_period
#print axioms cell_axis_section_at
end HigherReconstruction.ContactFormal.HKR
