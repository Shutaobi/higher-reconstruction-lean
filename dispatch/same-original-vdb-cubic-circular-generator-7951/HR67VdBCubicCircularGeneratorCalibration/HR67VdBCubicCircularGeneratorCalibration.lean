import HigherReconstruction.MoserEuler

/-! The first nonzero VdB (11.10) calibration uses the actual
three-letter homogeneous piece and the existing Moser cyclic
derivative. The three positions are counted even when letters
coincide. The signed consumer is conditional on the cubic prefix
read of the same source, not on a supplied comparison of differentials. -/
noncomputable section
namespace HigherReconstruction.Moser
open scoped Classical
universe u
variable {k X : Type u} [Field k]

private theorem vdbCubicCalibration_wt (w : List X) :
    wt (fun _ : X => 1) w = w.length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change 1 + wt (fun _ : X => 1) w = w.length + 1
    rw [ih, Nat.add_comm 1]

private theorem vdbCubicCalibration_wordCases (w : List X) (h : w.length = 3) :
    ∃ a b c : X, w = [a,b,c] := by
  cases w with
  | nil => simp at h
  | cons a w =>
    cases w with
    | nil => simp at h
    | cons b w =>
      cases w with
      | nil => simp at h
      | cons c w =>
        have hz : w.length = 0 := by
          simp only [List.length_cons] at h
          omega
        rw [List.length_eq_zero_iff.mp hz]
        exact ⟨a,b,c,rfl⟩

variable [DecidableEq X]

private theorem vdbCubicCalibration_wordCoeff (v w : List X) :
    word k v w = if w = v then (1 : k) else 0 := by
  by_cases h : w = v
  · subst v
    simp [word]
  · rw [if_neg h]
    exact Finsupp.single_eq_of_ne h

private theorem vdbCubicCalibration_atPosition
    (a x : X) (u v w t : List X)
    (h : (a = x ∧ u = v) ↔ w = t) :
    ((if a = x then word k v else 0) : Poly k X) u = word k t w := by
  by_cases ha : a = x
  · rw [if_pos ha, vdbCubicCalibration_wordCoeff, vdbCubicCalibration_wordCoeff]
    have he : u = v ↔ w = t :=
      ⟨fun hu => h.mp ⟨ha,hu⟩, fun hw => (h.mpr hw).2⟩
    by_cases hu : u = v
    · rw [if_pos hu, if_pos (he.mp hu)]
    · rw [if_neg hu, if_neg (fun hw => hu (he.mpr hw))]
  · rw [if_neg ha, Finsupp.zero_apply, vdbCubicCalibration_wordCoeff,
      if_neg (fun hw => ha (h.mpr hw).1)]

private theorem vdbCubicCalibration_derivWord (a b c x y z : X) :
    deriv k a (word k [x,y,z]) [b,c] =
      word k [x,y,z] [a,b,c] + word k [x,y,z] [c,a,b] + word k [x,y,z] [b,c,a] := by
  have h₀ : (a = x ∧ [b,c] = [y,z]) ↔ [a,b,c] = [x,y,z] := by
    constructor
    · rintro ⟨h₁,h₂⟩
      rw [h₁,h₂]
    · intro hc
      exact List.cons.inj hc
  have h₁ : (a = y ∧ [b,c] = [z,x]) ↔ [c,a,b] = [x,y,z] := by
    constructor
    · rintro ⟨ha,hbc⟩
      have hh := List.cons.inj hbc
      rw [ha,hh.1,(List.cons.inj hh.2).1]
    · intro h
      have hh := List.cons.inj h
      have ht := List.cons.inj hh.2
      exact ⟨ht.1, by rw [(List.cons.inj ht.2).1,hh.1]⟩
  have h₂ : (a = z ∧ [b,c] = [x,y]) ↔ [b,c,a] = [x,y,z] := by
    constructor
    · rintro ⟨ha,hbc⟩
      have hh := List.cons.inj hbc
      rw [ha,hh.1,(List.cons.inj hh.2).1]
    · intro h
      have hh := List.cons.inj h
      have ht := List.cons.inj hh.2
      exact ⟨(List.cons.inj ht.2).1, by rw [hh.1,ht.1]⟩
  have r₀ := vdbCubicCalibration_atPosition (k:=k) a x [b,c] [y,z] [a,b,c] [x,y,z] h₀
  have r₁ := vdbCubicCalibration_atPosition (k:=k) a y [b,c] [z,x] [c,a,b] [x,y,z] h₁
  have r₂ := vdbCubicCalibration_atPosition (k:=k) a z [b,c] [x,y] [b,c,a] [x,y,z] h₂
  rw [deriv_word]
  change (((if a = x then word k [y,z] else 0) +
      ((if a = y then word k [z,x] else 0) +
      ((if a = z then word k [x,y] else 0) + 0))) : Poly k X) [b,c] = _
  rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
    Finsupp.zero_apply, add_zero, r₀, r₁, r₂]
  exact (add_assoc _ _ _).symm

/-- Coefficient grouping before dividing by the length, for the genuine
cubic piece. In particular this is not a trace-quotient statement. -/
theorem vdbCubicCalibration_derivCoeff (P : Poly k X)
    (hP : P ∈ homogeneous k (fun _ : X => 1) 3) (a b c : X) :
    deriv k a P [b,c] = P [a,b,c] + P [c,a,b] + P [b,c,a] := by
  induction hP using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨w, hw, rfl⟩ := hp
    obtain ⟨x,y,z,rfl⟩ := vdbCubicCalibration_wordCases w
      ((vdbCubicCalibration_wt w).symm.trans hw)
    exact vdbCubicCalibration_derivWord a b c x y z
  | zero => simp
  | add p q _ _ hp hq =>
    rw [map_add]
    simp only [Finsupp.add_apply, hp, hq]
    ac_rfl
  | smul s p _ hp =>
    rw [map_smul]
    simp only [Finsupp.smul_apply, hp, smul_add]

/-- The signed reverse-coordinate test: if the same source's actual
Hamiltonian prefix has these rotation and coefficient reads, the
cubic calibration yields the indicated old reverse output coefficient. -/
theorem vdbCubicCalibration_negativeReverse [CharZero k] (P : Poly k X)
    (hP : P ∈ homogeneous k (fun _ : X => 1) 3) (a b c : X) (x : k)
    (hrotate₀ : P [a,b,c] = P [b,c,a])
    (hrotate₁ : P [b,c,a] = P [c,a,b])
    (hprefix : P [a,b,c] = -x) :
    -(deriv k a (((3 : k)⁻¹) • P) [b,c]) = x := by
  have h₁ : P [b,c,a] = P [a,b,c] := hrotate₀.symm
  have h₂ : P [c,a,b] = P [a,b,c] := hrotate₁.symm.trans h₁
  rw [map_smul, Finsupp.smul_apply, vdbCubicCalibration_derivCoeff P hP,
    h₁, h₂, smul_eq_mul]
  let y : k := P [a,b,c]
  have h3 : (3 : k) ≠ 0 := Nat.cast_ne_zero.mpr (by decide : (3 : ℕ) ≠ 0)
  have hy : y + y + y = (3 : k) * y := by
    calc
      _ = (3 : ℕ) • y := by
        change y + y + y = (2 + 1 : ℕ) • y
        rw [add_nsmul, two_nsmul, one_nsmul]
      _ = _ := nsmul_eq_mul _ _
  change -((3 : k)⁻¹ * (y + y + y)) = x
  rw [hy, ← mul_assoc, inv_mul_cancel₀ h3, one_mul]
  change -(P [a,b,c]) = x
  rw [hprefix, neg_neg]

#print axioms vdbCubicCalibration_derivCoeff
#print axioms vdbCubicCalibration_negativeReverse
end HigherReconstruction.Moser
end
