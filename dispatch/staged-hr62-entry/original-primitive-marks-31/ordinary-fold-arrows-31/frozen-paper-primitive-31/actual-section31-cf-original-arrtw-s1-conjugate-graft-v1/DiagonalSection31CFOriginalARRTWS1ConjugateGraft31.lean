import HigherReconstruction.DiagonalSection31CFOriginalARRTWConjugateEllipsoid31
import HigherReconstruction.DiagonalSection31CFOriginalA5S1AerialPairCoordinates31
import Mathlib.Tactic.Ring

/-! The single Type-I S₁ collar at the literal first and moving aerial
labels: the conjugate cluster uses exactly the same r. The mixed
reflected propagator still pairs the conjugate SOURCE with the
unchanged upper TARGET, so its unscaled residual does not collide. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

def cf31ARRTWS1ChildLabel31 (b n : ℕ) : Bool → CFDoubleLabels31 (b+1) n
  | false => .inl 0
  | true => .inl (cf31A5S1PairMoving b)

def cf31ARRTWS1ChildVector31 (v : ℝ × ℝ) : Bool → ℝ × ℝ
  | false => -v
  | true => v

def cf31ARRTWS1ChildGraft31 (ζ v : ℝ × ℝ) (r : ℝ) (j : Bool) : ℝ × ℝ :=
  ζ + r • cf31ARRTWS1ChildVector31 v j

private theorem cf31ARRTWS1ChildConjugate31 (v : ℝ × ℝ) (j : Bool) :
    bar (cf31ARRTWS1ChildVector31 v j) = cf31ARRTWS1ChildVector31 (bar v) j := by
  cases j
  · rfl
  · rfl

theorem cf31ARRTWS1ChildGraft_conjugate31 (ζ v : ℝ × ℝ) (r : ℝ) (j : Bool) :
    bar (cf31ARRTWS1ChildGraft31 ζ v r j) = cf31ARRTWS1ChildGraft31 (bar ζ) (bar v) r j := by
  unfold cf31ARRTWS1ChildGraft31
  rw [← cf31ARRTWS1ChildConjugate31]
  apply Prod.ext
  · rfl
  · let w := cf31ARRTWS1ChildVector31 v j
    change -(ζ.2 + r*w.2) = -ζ.2 + r*(-w.2)
    ring

theorem cf31ARRTWS1ChildGraft_originalLabels31
    (U : CFConfPlus31 ℝ (b+1) n) (ζ v : ℝ × ℝ) (r : ℝ)
    (h : ∀ j, cf31DoubleOpenPoint U (cf31ARRTWS1ChildLabel31 b n j) =
      cf31ARRTWS1ChildGraft31 ζ v r j) (j : Bool) :
    cf31DoubleOpenPoint U (cf31ARRTWDoubledConjugate31 (b+1) n
      (cf31ARRTWS1ChildLabel31 b n j)) = cf31ARRTWS1ChildGraft31 (bar ζ) (bar v) r j := by
  rw [cf31ARRTWDoubledConjugate_open31, h, cf31ARRTWS1ChildGraft_conjugate31]

/-- Precisely the second direction of the harmonic edge from the first
aerial to the moving aerial: not the pair of the two reflected leaves.
At the S₁ boundary r=0 it is the fixed direction straight down. -/
theorem cf31ARRTWS1ChildGraft_mixedReflectedGap31 (ζ v : ℝ × ℝ) (r : ℝ) :
    cf31ARRTWS1ChildGraft31 (bar ζ) (bar v) r false -
      cf31ARRTWS1ChildGraft31 ζ v r true = (-2*r*v.1,-2*ζ.2) := by
  apply Prod.ext
  · change (ζ.1 + r*(-v.1)) - (ζ.1 + r*v.1) = -2*r*v.1
    ring
  · change (-ζ.2 + r*(-(-v.2))) - (ζ.2 + r*v.2) = -2*ζ.2
    ring

theorem cf31ARRTWS1ChildGraft_mixedReflectedGap_pos31 (ζ v : ℝ × ℝ)
    (r : ℝ) (h : 0 < ζ.2) :
    0 < radius (cf31ARRTWS1ChildGraft31 (bar ζ) (bar v) r false -
      cf31ARRTWS1ChildGraft31 ζ v r true) := by
  rw [cf31ARRTWS1ChildGraft_mixedReflectedGap31]
  change 0 < (-2*r*v.1)*(-2*r*v.1) + (-2*ζ.2)*(-2*ζ.2)
  have hn : (-2:ℝ)*ζ.2 ≠ 0 := mul_ne_zero (by norm_num) h.ne'
  exact add_pos_of_nonneg_of_pos (mul_self_nonneg _)
    (by simpa only [pow_two] using (sq_pos_of_ne_zero hn))

#print axioms cf31ARRTWS1ChildGraft_conjugate31
#print axioms cf31ARRTWS1ChildGraft_originalLabels31
#print axioms cf31ARRTWS1ChildGraft_mixedReflectedGap31
#print axioms cf31ARRTWS1ChildGraft_mixedReflectedGap_pos31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
