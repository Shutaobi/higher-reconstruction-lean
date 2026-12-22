import HigherReconstruction.OddRoofSeries
import HigherReconstruction.OddRoofMC

/-! Formal conjugation with logarithm X. Our sign convention gives
Y'=[X,Y]. The actual MC interval therefore uses β=-X. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
  HigherReconstruction.Characteristic
variable {k A : Type*} [Field k] {g : A → ℤ} {p : ℤ}
set_option maxHeartbeats 900000

namespace Gauge
open Finset
variable {X U : Co k A}

def Y (g : A → ℤ) (X U : Co k A) : ℕ → Co k A
  | 0 => U
  | n+1 => ((n:k)+1)⁻¹ • bracket g 0 1 X (Y g X U n)

def F (g : A → ℤ) (X U : Co k A) (n : ℕ) :=
  packL g 1 (Y g X U n)

theorem Y_grade (hX : ArrayGraded g 0 X) (hU : ArrayGraded g 1 U) (n : ℕ) :
    ArrayGraded g 1 (Y g X U n) := by
  induction n with
  | zero => exact hU
  | succ n ih =>
    have h := bracket_form hX ih
    rw [zero_add] at h
    intro w z hz
    rw [Y,Pi.smul_apply] at hz
    exact h w z (Finsupp.support_smul hz)

variable [CharZero k]

theorem Y_step (g : A → ℤ) (X U : Co k A) (n : ℕ) :
    ((n:k)+1) • Y g X U (n+1) = bracket g 0 1 X (Y g X U n) := by
  have nz : (n:k)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [Y,smul_inv_smul₀ nz]

theorem F_step (hX : ArrayGraded g 0 X) (hU : ArrayGraded g 1 U) (n : ℕ) :
    Series.slope k (F g X U) n =
      pack g 0 X * F g X U n - F g X U n * pack g 0 X := by
  have e := pack_bracket hX (Y_grade hX hU n)
  rw [zero_add] at e
  rw [Series.slope,F,← map_smul,Y_step]
  change pack g 1 (bracket g 0 1 X (Y g X U n)) = _
  rw [e]
  change Characteristic.comm 0 1 _ _ = _
  rw [Characteristic.comm,zero_mul,sign_zero,one_smul]
  rfl

omit [CharZero k] in
theorem F_initial (h : U [] = 0) (g : A → ℤ) (X : Co k A) :
    F g X U 0 = insertionBar g U := pack_uncurved g h

theorem F_square (hX : ArrayGraded g 0 X) (hU : ArrayGraded g 1 U)
    (h : U [] = 0) (sq : (insertionBar g U).comp (insertionBar g U) = 0) (n : ℕ) :
    Series.star (F g X U) (F g X U) n = 0 := by
  apply Series.square k (F_step hX hU)
  rw [F_initial h]
  exact sq

omit [CharZero k] in
theorem plus_comm (g : A → ℤ) (f h : Co k A) :
    bracket g 1 1 f h = readL (pack g 1 f * pack g 1 h + pack g 1 h * pack g 1 f) := by
  rw [← read_bracket,Characteristic.comm,one_mul,sign_one,
    AlgebraBar.op_neg_smul,one_smul,sub_neg_eq_add]
  rfl

omit [CharZero k] in
theorem reversed {R : Type*} [AddCommMonoid R] (a : ℕ → ℕ → R) (n : ℕ) :
    (∑ i ∈ range (n+1), a (n-i) i) = ∑ i ∈ range (n+1), a i (n-i) := by
  rw [← sum_range_reflect (fun i => a i (n-i)) (n+1)]
  apply sum_congr rfl
  intro i hi
  have h := mem_range.mp hi
  simp only [Nat.add_sub_cancel,show n-(n-i)=i by omega]

theorem Y_square (hX : ArrayGraded g 0 X) (hU : ArrayGraded g 1 U)
    (h : U [] = 0) (sq : (insertionBar g U).comp (insertionBar g U) = 0) (n : ℕ) :
    (∑ i ∈ range (n+1), bracket g 1 1 (Y g X U i) (Y g X U (n-i))) = 0 := by
  simp only [plus_comm,← map_sum,sum_add_distrib]
  change readL ((∑ i ∈ range (n+1), F g X U i * F g X U (n-i)) +
    ∑ i ∈ range (n+1), F g X U (n-i) * F g X U i) = 0
  rw [reversed (fun i j => F g X U i * F g X U j) n]
  have e := F_square hX hU h sq n
  rw [Series.star] at e
  rw [e,add_zero,map_zero]

#print axioms Y_grade
#print axioms F_step
#print axioms F_square
#print axioms Y_square
end Gauge
end HigherReconstruction.OddRoof.Taylor
