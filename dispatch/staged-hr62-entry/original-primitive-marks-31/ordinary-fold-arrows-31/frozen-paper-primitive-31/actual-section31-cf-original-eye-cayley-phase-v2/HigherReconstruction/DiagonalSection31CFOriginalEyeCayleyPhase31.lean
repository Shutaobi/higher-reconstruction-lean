import HigherReconstruction.DiagonalSection31CFOriginalOrbitHarmonicPhase31

/-! Cayley coordinates of the same first-aerial-i harmonic pair.  On
the open eye the printed phase is the unit direction of this disk
coordinate.  No assertion about the compactification charts is used. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle

def cf31EyeCayley (q : ℝ × ℝ) : ℝ × ℝ :=
  let d := q.1*q.1 + (1+q.2)*(1+q.2)
  ((q.1*q.1+q.2*q.2-1)/d, -(2*q.1)/d)

private theorem cf31EyeCayley_dPos (q : ℝ × ℝ) (h : 0 < q.2) :
    0 < q.1*q.1+(1+q.2)*(1+q.2) :=
  add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_pos (by linarith) (by linarith))

theorem cf31EyeCayley_radius (q : ℝ × ℝ) (h : 0 < q.2) :
    radius (cf31EyeCayley q) =
      (q.1*q.1+(q.2-1)*(q.2-1))/(q.1*q.1+(1+q.2)*(1+q.2)) := by
  let d : ℝ := q.1*q.1+(1+q.2)*(1+q.2)
  let a : ℝ := q.1*q.1+q.2*q.2-1
  let b : ℝ := -(2*q.1)
  let n : ℝ := q.1*q.1+(q.2-1)*(q.2-1)
  have e : a*a+b*b = n*d := by
    dsimp [a,b,n,d]
    ring
  have hd : d ≠ 0 := (cf31EyeCayley_dPos q h).ne'
  change (a/d)*(a/d)+(b/d)*(b/d) = n/d
  rw [div_mul_div_comm,div_mul_div_comm,← add_div,e]
  exact mul_div_mul_right _ _ hd

theorem cf31EyeCayley_punctured (q : ℝ × ℝ) (h : 0 < q.2) (hp : q ≠ ((0:ℝ),1)) :
    0 < radius (cf31EyeCayley q) ∧ radius (cf31EyeCayley q) < 1 := by
  have n : 0 < q.1*q.1+(q.2-1)*(q.2-1) := by
    by_cases hx : q.1 = 0
    · have hy : q.2-1 ≠ 0 := by
        intro eq
        apply hp
        exact Prod.ext hx (sub_eq_zero.mp eq)
      exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr hy)
    · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr hx) (mul_self_nonneg _)
  have d := cf31EyeCayley_dPos q h
  rw [cf31EyeCayley_radius q h]
  refine ⟨div_pos n d,(div_lt_one d).2 ?_⟩
  have e : q.1*q.1+(1+q.2)*(1+q.2) -
      (q.1*q.1+(q.2-1)*(q.2-1)) = 4*q.2 := by ring
  have ep : 0 < 4*q.2 := mul_pos (by norm_num) h
  apply sub_pos.mp
  rwa [e]

theorem cf31EyeCayley_phase (q : ℝ × ℝ) (h : 0 < q.2) (hp : q ≠ ((0:ℝ),1)) :
    cf31HarmonicPairPhase ((0:ℝ),1) q = cf31UnitPhase (cf31EyeCayley q) := by
  let d : ℝ := q.1*q.1+(1+q.2)*(1+q.2)
  let n : ℝ := q.1*q.1+(q.2-1)*(q.2-1)
  let a : ℝ := q.1*q.1+q.2*q.2-1
  let b : ℝ := -(2*q.1)
  let R := Real.sqrt d
  let S := Real.sqrt n
  let c := Real.sqrt (radius (cf31EyeCayley q))
  have hd : 0 < d := cf31EyeCayley_dPos q h
  have hn : 0 < n := by
    have hw := (cf31EyeCayley_punctured q h hp).1
    rw [cf31EyeCayley_radius q h] at hw
    change 0 < n / d at hw
    simpa only [zero_mul] using (lt_div_iff₀ hd).mp hw
  have hR : R ≠ 0 := (Real.sqrt_pos.2 hd).ne'
  have hS : S ≠ 0 := (Real.sqrt_pos.2 hn).ne'
  have hRR : R*R = d := by
    simpa only [pow_two] using Real.sq_sqrt hd.le
  have hc : c = S/R := by
    change Real.sqrt (radius (cf31EyeCayley q)) = Real.sqrt n / Real.sqrt d
    calc
      Real.sqrt (radius (cf31EyeCayley q)) = Real.sqrt (n/d) :=
        congrArg Real.sqrt (cf31EyeCayley_radius q h)
      _ = Real.sqrt n / Real.sqrt d := Real.sqrt_div hn.le d
  have hdn : radius (((0:ℝ),1)-q) = n := by
    change (0-q.1)*(0-q.1)+(1-q.2)*(1-q.2) = n
    dsimp [n]
    ring
  have hdr : radius (bar ((0:ℝ),1)-q) = d := by
    change (0-q.1)*(0-q.1)+(-1-q.2)*(-1-q.2) = d
    dsimp [d]
    ring
  unfold cf31HarmonicPairPhase cf31UnitPhase
  rw [hdn,hdr]
  apply Prod.ext
  · change ((0-q.1)/S)*((0-q.1)/R) - ((1-q.2)/S)*(-((-1-q.2)/R)) = (a/d)/c
    rw [hc,← hRR]
    dsimp [a]
    field_simp [hR,hS] <;> ring
  · change ((1-q.2)/S)*((0-q.1)/R) + ((0-q.1)/S)*(-((-1-q.2)/R)) = (b/d)/c
    rw [hc,← hRR]
    dsimp [b]
    field_simp [hR,hS] <;> ring

#print axioms cf31EyeCayley_radius
#print axioms cf31EyeCayley_punctured
#print axioms cf31EyeCayley_phase
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
end
