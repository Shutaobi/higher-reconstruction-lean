import HigherReconstruction.DiagonalSection31CFOriginalOrbitHarmonicPhase31

/-! The upper, source-on-ground boundary of the *same* ordered eye:
normalize the other aerial label to i, so the source is (a,0).
The original harmonic formula is defined on this reduced pair and
its tangential circle-form pullback vanishes.  This does not identify
a large compactification's face or its forgetful restriction. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle

theorem cf31UpperEyelid_harmonicPhase (a : ℝ) :
    cf31HarmonicPairPhase (a,(0:ℝ)) ((0:ℝ),1) = (1,0) := by
  let q : ℝ × ℝ := (a,-1)
  have direct : (a,(0:ℝ)) - ((0:ℝ),1) = q := by
    apply Prod.ext
    · exact sub_zero a
    · exact zero_sub (1:ℝ)
  have real : bar (a,(0:ℝ)) = (a,0) := by
    apply Prod.ext
    · rfl
    · exact neg_zero
  have hq : 0 < radius q := by
    change (0:ℝ) < a*a+(-1)*(-1)
    rw [neg_mul_neg,mul_one]
    exact add_pos_of_nonneg_of_pos (mul_self_nonneg a) zero_lt_one
  unfold cf31HarmonicPairPhase
  simp only [real,direct]
  apply Prod.ext
  · let p := cf31UnitPhase q
    change p.1*p.1-p.2*(-p.2) = 1
    calc
      _ = radius p := by
        change p.1*p.1-p.2*(-p.2) = p.1*p.1+p.2*p.2
        ring
      _ = 1 := cf31UnitPhase_radius q hq
  · let p := cf31UnitPhase q
    change p.2*p.1+p.1*(-p.2) = 0
    ring

theorem cf31UpperEyelid_tangentCircle_zero (a v : ℝ) :
    cf31CircleForm (cf31HarmonicPairPhase (a,(0:ℝ)) ((0:ℝ),1))
      (deriv (fun t : ℝ => (cf31HarmonicPairPhase (a+t*v,(0:ℝ)) ((0:ℝ),1)).1) 0,
       deriv (fun t : ℝ => (cf31HarmonicPairPhase (a+t*v,(0:ℝ)) ((0:ℝ),1)).2) 0) = 0 := by
  have e₁ : (fun t : ℝ => (cf31HarmonicPairPhase (a+t*v,(0:ℝ)) ((0:ℝ),1)).1) =
      (fun _ : ℝ => (1:ℝ)) := by
    funext t
    exact congrArg Prod.fst (cf31UpperEyelid_harmonicPhase (a+t*v))
  have e₂ : (fun t : ℝ => (cf31HarmonicPairPhase (a+t*v,(0:ℝ)) ((0:ℝ),1)).2) =
      (fun _ : ℝ => (0:ℝ)) := by
    funext t
    exact congrArg Prod.snd (cf31UpperEyelid_harmonicPhase (a+t*v))
  rw [e₁,e₂,deriv_const,deriv_const]
  unfold cf31CircleForm
  rw [mul_zero,mul_zero,sub_self]

#print axioms cf31UpperEyelid_harmonicPhase
#print axioms cf31UpperEyelid_tangentCircle_zero
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
end
