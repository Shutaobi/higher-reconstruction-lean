import HigherReconstruction.DiagonalSection31CFOriginalA5S1AerialPairCoordinates31
import HigherReconstruction.DiagonalSection31CFOriginalForgetReadsHarmonicPhase31

/-! The first two aerial labels in the literal published S₁ collar.
Their direct gap has the common ancestor scale ρ, but the reflected
source lies in the conjugate cluster and its gap does not. For a
ground target, neither gap acquires this scale. The outer coordinates
and all other labels of the existing chart are left unchanged. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

abbrev CFAerialPairCollarParameters31 (b n : ℕ) := Chart ℝ b n × (ℝ × (ℝ × ℝ))

def cf31A5S1DirectResidual31 (z : CFAerialPairCollarParameters31 b n) : ℝ × ℝ :=
  -z.2.2

def cf31A5S1ReflectedResidual31 (z : CFAerialPairCollarParameters31 b n) : ℝ × ℝ :=
  (-z.2.1 * z.2.2.1, -(2 + z.2.1 * z.2.2.2))

def cf31A5S1GroundDirectResidual31 (j : Fin n) (z : CFAerialPairCollarParameters31 b n) :
    ℝ × ℝ :=
  (z.2.1 * z.2.2.1 - z.1 (.inr j), 1 + z.2.1 * z.2.2.2)

def cf31A5S1GroundReflectedResidual31 (j : Fin n) (z : CFAerialPairCollarParameters31 b n) :
    ℝ × ℝ :=
  (z.2.1 * z.2.2.1 - z.1 (.inr j), -(1 + z.2.1 * z.2.2.2))

theorem cf31A5S1Pair_aerialGaps31 (z : CFAerialPairCollarParameters31 b n) :
    let X := cf31A5S1PairChart z.1 z.2.1 z.2.2
    aerial X 0 - point X (.inl (cf31A5S1PairMoving b)) =
        z.2.1 • cf31A5S1DirectResidual31 z ∧
      bar (aerial X 0) - point X (.inl (cf31A5S1PairMoving b)) =
        (1 : ℝ) • cf31A5S1ReflectedResidual31 z := by
  constructor
  · apply Prod.ext
    · change 0 - z.2.1 * z.2.2.1 = z.2.1 * (-z.2.2.1)
      ring
    · change 1 - (1 + z.2.1 * z.2.2.2) = z.2.1 * (-z.2.2.2)
      ring
  · apply Prod.ext
    · change 0 - z.2.1 * z.2.2.1 = 1 * (-z.2.1 * z.2.2.1)
      ring
    · change (-1 : ℝ) - (1 + z.2.1 * z.2.2.2) = 1 * (-(2 + z.2.1 * z.2.2.2))
      ring

theorem cf31A5S1Pair_groundGaps31 (j : Fin n) (z : CFAerialPairCollarParameters31 b n) :
    let X := cf31A5S1PairChart z.1 z.2.1 z.2.2
    aerial X (cf31A5S1PairMoving b) - point X (.inr j) =
        (1 : ℝ) • cf31A5S1GroundDirectResidual31 j z ∧
      bar (aerial X (cf31A5S1PairMoving b)) - point X (.inr j) =
        (1 : ℝ) • cf31A5S1GroundReflectedResidual31 j z := by
  constructor
  · apply Prod.ext
    · change z.2.1 * z.2.2.1 - z.1 (.inr j) = 1 * (z.2.1 * z.2.2.1 - z.1 (.inr j))
      rw [one_mul]
    · change (1 + z.2.1 * z.2.2.2) - 0 = 1 * (1 + z.2.1 * z.2.2.2)
      rw [sub_zero,one_mul]
  · apply Prod.ext
    · change z.2.1 * z.2.2.1 - z.1 (.inr j) = 1 * (z.2.1 * z.2.2.1 - z.1 (.inr j))
      rw [one_mul]
    · change (-(1 + z.2.1 * z.2.2.2)) - 0 = 1 * (-(1 + z.2.1 * z.2.2.2))
      rw [sub_zero,one_mul]

theorem cf31A5S1Pair_aerialResidualRadii31 (x : Chart ℝ b n) (u : ℝ × ℝ)
    (hu : 0 < radius u) :
    0 < radius (cf31A5S1DirectResidual31 (x,(0,u))) ∧
      0 < radius (cf31A5S1ReflectedResidual31 (x,(0,u))) := by
  constructor
  · have hr : radius (cf31A5S1DirectResidual31 (b:=b) (n:=n) (x,(0,u))) = radius u := by
      change (-u.1)*(-u.1)+(-u.2)*(-u.2) = u.1*u.1+u.2*u.2
      ring
    rw [hr]
    exact hu
  · change 0 < (- (0:ℝ) * u.1) * (- (0:ℝ) * u.1) +
      (-(2 + (0:ℝ)*u.2)) * (-(2 + (0:ℝ)*u.2))
    norm_num

theorem cf31A5S1Pair_groundResidualRadii31 (x : Chart ℝ b n) (u : ℝ × ℝ) (j : Fin n) :
    0 < radius (cf31A5S1GroundDirectResidual31 j (x,(0,u))) ∧
      0 < radius (cf31A5S1GroundReflectedResidual31 j (x,(0,u))) := by
  constructor
  · change 0 < ((0:ℝ)*u.1 - x (.inr j))*((0:ℝ)*u.1 - x (.inr j)) +
      (1 + (0:ℝ)*u.2)*(1+(0:ℝ)*u.2)
    have hs := mul_self_nonneg (x (.inr j))
    nlinarith only [hs]
  · change 0 < ((0:ℝ)*u.1 - x (.inr j))*((0:ℝ)*u.1 - x (.inr j)) +
      (-(1 + (0:ℝ)*u.2))*(-(1+(0:ℝ)*u.2))
    have hs := mul_self_nonneg (x (.inr j))
    nlinarith only [hs]

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31A5S1Pair_aerialGaps31
#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31A5S1Pair_groundGaps31
#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31A5S1Pair_aerialResidualRadii31
#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31A5S1Pair_groundResidualRadii31
