import HigherReconstruction.GWScale

/-!
# Weighted Euler identity within each fixed-length component
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Jacobi
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.Moser
open HigherReconstruction.CompletedPathProduct (sumCuts sumCuts_congr sumCuts_zero
  sumCuts_only_first wordDegree sumCuts_add sumCuts_mul_left sumCuts_mul_right)
open scoped TensorProduct Classical
universe u
variable {k J : Type u} [Field k]

namespace Weights
open Chain
variable {w : J → ℕ}

variable [Fintype J] [CharZero k]

theorem euler_length (hw : ∀ a, 0 < w a) {n : ℕ} (hn : 0 < n)
    {p : Poly k J} (hp : p ∈ homogeneous k (order J) n) :
    (∑ i, (w i : k) • trace k J (pre k i
      (deriv k i (coeffScale w (fun m => (m:k)⁻¹) p)))) = trace k J p := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨u,hu,rfl⟩ := hp
    rw [weightLength] at hu
    have hd : 0 < wt w u := lt_of_lt_of_le (by omega : 0 < u.length) (wt_lower hw u)
    rw [coeffScale_word]
    simp only [map_smul]
    simp_rw [smul_comm _ (wt w u : k)⁻¹,← Finset.smul_sum,
      euler_piece w (word_mem w u rfl)]
    rw [←mul_smul,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)),one_smul]
  | zero => simp
  | add a b _ _ ha hb =>
    simp only [map_add,smul_add,Finset.sum_add_distrib,ha,hb]
  | smul r a _ ha =>
    simp only [map_smul]
    simp_rw [smul_comm _ r,←Finset.smul_sum,ha]

def correct (w : J → ℕ) (P : Series k J) (i : J) : Series k J :=
  (w i : k) • dCyc (order J) i (scale w (fun m => (m:k)⁻¹) P)

omit [Fintype J] [CharZero k] in
theorem correct_value (w : J → ℕ) (P : Series k J) (i : J) :
    correct w P i = (w i : k) •
      scale w (fun m => ((m+w i : ℕ):k)⁻¹) (dCyc (order J) i P) := by
  apply congrArg (fun x : Series k J => (w i : k) • x)
  funext n
  exact coeffScale_commutes _ _ _ _

omit [Fintype J] [CharZero k] in
theorem correct_valid (w : J → ℕ) {P : Series k J} (hp : Valid P) (i : J) :
    Valid (correct w P i) := by
  intro n
  exact Submodule.smul_mem _ _ (dCyc_graded i (scaled_valid w (fun m => (m:k)⁻¹) hp) n)

theorem corrected_euler (hw : ∀ a, 0 < w a) {P : Series k J} (hp : Valid P) (hz : P 0 = 0)
    (n : ℕ) : trace k J (P n) =
      trace k J ((∑ i, arrowTimes (order J) i (correct w P i)) n) := by
  rw [Finset.sum_apply,map_sum]
  cases n with
  | zero => simp [hz,arrowTimes,order]
  | succ n =>
    simp only [arrowTimes,order,if_pos (show 1 ≤ n+1 by omega),Nat.add_sub_cancel,
      correct,Pi.smul_apply,dCyc,scale,map_smul]
    exact (euler_length hw (Nat.succ_pos n) (hp _)).symm

#print axioms corrected_euler
#print axioms correct_value
end Weights
end HigherReconstruction.PCDual.GZ.Jacobi
