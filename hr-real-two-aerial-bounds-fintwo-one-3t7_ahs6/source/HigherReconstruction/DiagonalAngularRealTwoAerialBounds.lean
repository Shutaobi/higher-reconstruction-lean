import HigherReconstruction.DiagonalAngularRealTwoAerialActualRows
import Mathlib.Data.Real.Sqrt

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.RealTwoAerial

def literalDomain : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ p ≠ (0, 1)}

private theorem two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  cases i using Fin.cases with
  | zero => exact Or.inl rfl
  | succ j =>
    have e : j = (0 : Fin 1) := Subsingleton.elim _ _
    subst j
    exact Or.inr rfl

theorem chart_domain (q : Chart ℝ 1 0) :
    ((∀ i, 0 < (aerial q i).2) ∧ Function.Injective (aerial q) ∧
      StrictMono (fun j => q (.inr j))) ↔
    (q (axes 0), q (axes 1)) ∈ literalDomain := by
  constructor
  · rintro ⟨hpos, hinj, _⟩
    refine ⟨hpos 1, ?_⟩
    intro h
    have e : aerial q (1 : Fin 2) = aerial q 0 := h
    exact (by decide : (1 : Fin 2) ≠ 0) (hinj e)
  · intro hp
    refine ⟨?_, ?_, ?_⟩
    · intro i
      have hi : i = 0 ∨ i = 1 := two_cases i
      rcases hi with rfl | rfl
      · exact zero_lt_one
      · exact hp.1
    · intro i j h
      have hi : i = 0 ∨ i = 1 := two_cases i
      have hj : j = 0 ∨ j = 1 := two_cases j
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · rfl
      · exact (hp.2 h.symm).elim
      · exact (hp.2 h).elim
      · rfl
    · intro i
      exact Fin.elim0 i

private theorem radMinus_pos {p : ℝ × ℝ} (hp : p ∈ literalDomain) :
    0 < radMinus p.1 p.2 := by
  change 0 < p.1 ^ 2 + (p.2 - 1) ^ 2
  by_cases hx : p.1 = 0
  · have hy : p.2 - 1 ≠ 0 := fun h => hp.2 (Prod.ext hx (sub_eq_zero.mp h))
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hy)
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg _)

private theorem radPlus_one {p : ℝ × ℝ} (hp : p ∈ literalDomain) :
    1 ≤ radPlus p.1 p.2 := by
  change 1 ≤ p.1 ^ 2 + (p.2 + 1) ^ 2
  have hy : 0 < p.2 := hp.1
  nlinarith [sq_nonneg p.1, sq_nonneg p.2]

/-- The two coordinate lines are excluded only here; their nullity
belongs to the subsequent measure-theoretic assembly. -/
theorem near_bound {p : ℝ × ℝ} (hp : p ∈ literalDomain)
    (hx : p.1 ≠ 0) (hy : p.2 - 1 ≠ 0) :
    |density p.1 p.2| ≤ 4 / Real.sqrt (|p.1| * |p.2 - 1|) := by
  let u := |p.1|
  let v := |p.2 - 1|
  let a := radMinus p.1 p.2
  let b := radPlus p.1 p.2
  let s := Real.sqrt (u * v)
  have huv : 0 < u * v := mul_pos (abs_pos.mpr hx) (abs_pos.mpr hy)
  have hs : 0 < s := Real.sqrt_pos.mpr huv
  have hss : s ^ 2 = u * v := Real.sq_sqrt huv.le
  have ha : a = u ^ 2 + v ^ 2 := by
    change radMinus p.1 p.2 = |p.1| ^ 2 + |p.2 - 1| ^ 2
    rw [radMinus, sq_abs, sq_abs]
  have hu2 : u ^ 2 ≤ a := by nlinarith [sq_nonneg v]
  have huv_le : u * v ≤ a := by nlinarith [sq_nonneg (u - v)]
  have hus : u * s ≤ a := by nlinarith [sq_nonneg (u - s)]
  have ha0 : 0 < a := radMinus_pos hp
  have hb1 : 1 ≤ b := radPlus_one hp
  have hab : 0 < a * b := mul_pos ha0 (zero_lt_one.trans_le hb1)
  have ha_le : a ≤ a * b := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hb1 ha0.le
  change |4 * p.1 / (a * b)| ≤ 4 / s
  rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hab]
  change 4 * u / (a * b) ≤ 4 / s
  apply (div_le_div_iff₀ hab hs).2
  linarith [hus.trans ha_le]

theorem middle_bound {p : ℝ × ℝ} (hp : p ∈ literalDomain)
    (hx : |p.1| ≤ 2) (ha : 1 / 4 ≤ radMinus p.1 p.2) :
    |density p.1 p.2| ≤ 32 := by
  let a := radMinus p.1 p.2
  let b := radPlus p.1 p.2
  have ha0 : 0 < a := radMinus_pos hp
  have hb1 : 1 ≤ b := radPlus_one hp
  have hab : 0 < a * b := mul_pos ha0 (zero_lt_one.trans_le hb1)
  have ha_le : a ≤ a * b := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hb1 ha0.le
  have hlower : 1 / 4 ≤ a * b := ha.trans ha_le
  change |4 * p.1 / (a * b)| ≤ 32
  rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hab]
  exact (div_le_iff₀ hab).2 (by linarith)

theorem tail_bound {p : ℝ × ℝ} (hp : p ∈ literalDomain) {r : ℝ}
    (hr : 2 ≤ r) (hrsq : r ^ 2 = p.1 ^ 2 + p.2 ^ 2) :
    |density p.1 p.2| ≤ 16 / r ^ 3 := by
  let a := radMinus p.1 p.2
  let b := radPlus p.1 p.2
  have hpos : 0 < r := by linarith
  have hy : 0 < p.2 := hp.1
  have hx_le : |p.1| ≤ r := (sq_le_sq₀ (abs_nonneg _) hpos.le).1 (by
    rw [sq_abs, hrsq]
    nlinarith [sq_nonneg p.2])
  have hy_le : p.2 ≤ r := (sq_le_sq₀ hy.le hpos.le).1 (by
    rw [hrsq]
    nlinarith [sq_nonneg p.1])
  have hhalf : (r / 2) ^ 2 ≤ (r - 1) ^ 2 :=
    (sq_le_sq₀ (by linarith) (by linarith)).2 (by linarith)
  have ha : r ^ 2 / 4 ≤ a := by
    change r ^ 2 / 4 ≤ p.1 ^ 2 + (p.2 - 1) ^ 2
    nlinarith
  have hb : r ^ 2 ≤ b := by
    change r ^ 2 ≤ p.1 ^ 2 + (p.2 + 1) ^ 2
    nlinarith
  have hlower : 0 < (r ^ 2 / 4) * r ^ 2 := by positivity
  have hab_le : (r ^ 2 / 4) * r ^ 2 ≤ a * b :=
    (mul_le_mul_of_nonneg_right ha (sq_nonneg r)).trans
      (mul_le_mul_of_nonneg_left hb (radMinus_pos hp).le)
  have hab : 0 < a * b := hlower.trans_le hab_le
  change |4 * p.1 / (a * b)| ≤ 16 / r ^ 3
  rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hab]
  calc
    _ ≤ 4 * r / (a * b) := div_le_div_of_nonneg_right (by linarith) hab.le
    _ ≤ 4 * r / ((r ^ 2 / 4) * r ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) hlower hab_le
    _ = _ := by
      field_simp [ne_of_gt hpos]
      ring

#print axioms chart_domain
#print axioms near_bound
#print axioms middle_bound
#print axioms tail_bound
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.RealTwoAerial
end
