import HigherReconstruction.DiagonalSection31CFOriginalOrbitHarmonicPhase31

/-! The interior collision collar of the actual two-aerial harmonic pair.
The source is i, the target is i+r·u, with the same oriented unit direction
as the planar face. For positive r, only the singular direct normalization
is cancelled. The reflected factor is left literally unchanged. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle

def cf31AerialCollisionPoint (r : ℝ) (u : ℝ × ℝ) : ℝ × ℝ :=
  (r*u.1, 1+r*u.2)

def cf31AerialCollisionPhase (r : ℝ) (u : ℝ × ℝ) : ℝ × ℝ :=
  cf31PhaseMul (-u)
    (bar (cf31UnitPhase (bar ((0:ℝ),1) - cf31AerialCollisionPoint r u)))

theorem cf31AerialCollisionPhase_read (r : ℝ) (hr : 0 < r)
    (u : ℝ × ℝ) (hu : radius u = 1) :
    cf31HarmonicPairPhase ((0:ℝ),1) (cf31AerialCollisionPoint r u) =
      cf31AerialCollisionPhase r u := by
  have hd : radius (-u) = 1 := by
    change (-u.1)*(-u.1)+(-u.2)*(-u.2) = 1
    rw [neg_mul_neg,neg_mul_neg]
    exact hu
  have hp : 0 < radius (-u) := hd.symm ▸ zero_lt_one
  have e : ((0:ℝ),1) - cf31AerialCollisionPoint r u = r • (-u) := by
    apply Prod.ext
    · change 0-r*u.1 = r*(-u.1)
      ring
    · change 1-(1+r*u.2) = r*(-u.2)
      ring
  have hunit : cf31UnitPhase (-u) = -u := by
    unfold cf31UnitPhase
    rw [hd,Real.sqrt_one]
    apply Prod.ext
    · exact div_one _
    · exact div_one _
  unfold cf31HarmonicPairPhase cf31AerialCollisionPhase
  rw [e, cf31UnitPhase_pos_smul r hr (-u) hp, hunit]

theorem cf31AerialCollisionPhase_boundary (u : ℝ × ℝ) :
    cf31AerialCollisionPhase 0 u = (u.2,-u.1) := by
  have e : bar ((0:ℝ),1) - cf31AerialCollisionPoint 0 u = (0,-2) := by
    apply Prod.ext
    · change (0:ℝ)-0*u.1 = 0
      rw [zero_mul,sub_zero]
    · change (-1:ℝ)-(1+0*u.2) = -2
      rw [zero_mul,add_zero]
      norm_num
  have h : radius ((0,-2) : ℝ × ℝ) = 4 := by
    change (0:ℝ)*0+(-2)*(-2) = 4
    norm_num
  have hs : Real.sqrt (4:ℝ) = 2 := by
    calc
      Real.sqrt (4:ℝ) = Real.sqrt ((2:ℝ)^2) := by norm_num
      _ = (2:ℝ) := Real.sqrt_sq (by norm_num)
  unfold cf31AerialCollisionPhase
  rw [e]
  unfold cf31UnitPhase
  rw [h,hs]
  apply Prod.ext
  · change (-u.1)*(0/2) - (-u.2)*(-((-2:ℝ)/2)) = u.2
    ring
  · change (-u.2)*(0/2) + (-u.1)*(-((-2:ℝ)/2)) = -u.1
    ring

#print axioms cf31AerialCollisionPhase_read
#print axioms cf31AerialCollisionPhase_boundary
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
end
