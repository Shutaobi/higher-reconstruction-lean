import HigherReconstruction.MoserFormalCyclicFlow

/-! The formal chart identity sets the constant velocity exactly and
kills every higher coefficient, in the chosen real tangent coordinates. -/

noncomputable section
namespace HigherReconstruction.Moser.FormalFlow

open Matrix PowerSeries Finset
open scoped Matrix

variable {k o i : Type*} [Field k] [Fintype o] [DecidableEq o] [Fintype i]

def chartCoeffs (A B : Matrix o i k) (C₀ : Matrix i o k) (t : k)
    (v : o → k) (n : ℕ) : i → k :=
  fun j => coeff n ((formalSection A B C₀ t *ᵥ (fun p => C (v p))) j)

omit [Fintype o] [DecidableEq o] [Fintype i] in
theorem formal_entry (A B : Matrix o i k) (t : k) (x : o) (y : i) :
    formalPencil A B t x y =
      C ((1-t)*A x y + t*B x y) + X * C (B x y-A x y) := by
  simp only [formalPencil, formalParam, map_add, map_sub, map_one, map_mul]
  ring

omit [Fintype o] [DecidableEq o] in
theorem coeff_formalPencil_zero (A B : Matrix o i k) (t : k) (q : i → PowerSeries k) (x : o) :
    coeff 0 ((formalPencil A B t *ᵥ q) x) =
      (((1-t) • A + t • B) *ᵥ (fun j => coeff 0 (q j))) x := by
  simp only [Matrix.mulVec, dotProduct, map_sum, formal_entry, add_mul, map_add,
    mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul, add_zero,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

omit [Fintype o] [DecidableEq o] in
theorem coeff_formalPencil_succ (A B : Matrix o i k) (t : k) (q : i → PowerSeries k)
    (x : o) (n : ℕ) :
    coeff (n+1) ((formalPencil A B t *ᵥ q) x) =
      (((1-t) • A + t • B) *ᵥ (fun j => coeff (n+1) (q j))) x +
        ((B-A) *ᵥ (fun j => coeff n (q j))) x := by
  simp only [Matrix.mulVec, dotProduct, map_sum, formal_entry, add_mul, map_add,
    mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
    Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Finset.sum_add_distrib]

theorem chart_vel_zero (A B : Matrix o i k) (C₀ : Matrix i o k) (t : k)
    (v : o → k) (good : (((1-t) • A + t • B)*C₀).det ≠ 0) :
    ((1-t) • A + t • B) *ᵥ chartCoeffs A B C₀ t v 0 = v := by
  funext x
  unfold chartCoeffs
  rw [← coeff_formalPencil_zero, formal_chart_velocity _ _ _ _ good]
  exact PowerSeries.coeff_zero_C _

theorem chart_vel_succ (A B : Matrix o i k) (C₀ : Matrix i o k) (t : k)
    (v : o → k) (good : (((1-t) • A + t • B)*C₀).det ≠ 0) (n : ℕ) :
    ((1-t) • A + t • B) *ᵥ chartCoeffs A B C₀ t v (n+1) +
      (B-A) *ᵥ chartCoeffs A B C₀ t v n = 0 := by
  funext x
  simp only [Pi.add_apply, Pi.zero_apply]
  unfold chartCoeffs
  rw [← coeff_formalPencil_succ, formal_chart_velocity _ _ _ _ good, coeff_C]
  simp

#print axioms chart_vel_zero
#print axioms chart_vel_succ

end HigherReconstruction.Moser.FormalFlow
