import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialMixedPairZeroDirection31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWCodimPhase31
import Mathlib.Tactic.Ring

/-! The actual codimension-one graph's outgoing edge to the sole
outside ground has constant unit phase on the original zero-normal
face. This uses the two different retained pair subsets separately,
with the same target and the original direct/reflected sources.
There is no replacement by a choice of argument or a phase germ
hypothesis. A tangential derivative consumer is separate. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration

variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
variable (ha : 0 < F.aerials.card)
variable (y : (cfRealNearOuter31 F h).X (K:=ℝ))
variable (hAll : F.aerials = Finset.univ)

theorem cf31A5AllAerialEscapingCodimPhase_zero31
    (e : ↥G.arcs) (j : {j : Fin m // j ∉ F.grounds})
    (he : e.val.2 = .inr j.val)
    (z : cf31A5AllAerialMixedCommonOpen31 F h ha y hAll) (hz : z.val.2 = 0) :
    cf31ARRTWOriginalCodimPhase31 e
      (cf31A5AllAerialJointEllipsoidProduct31 F h ha y hAll z) = (1,0) := by
  let P := cf31A5CodimDirectPair31 e
  let Q := cf31A5CodimReflectedPair31 e
  let w := cf31A5AllAerialJointEllipsoidProduct31 F h ha y hAll z
  let ε : ℝ := (-1:ℝ)^F.before
  let a := cf31UnitPhase ((-ε,0) : ℝ × ℝ)
  have ht : cf31A5CodimTargetLabel31 e = .inr (.inr j.val) := by
    unfold cf31A5CodimTargetLabel31
    rw [he]
  have hp : cf31ARRTWPairDirection31 P (w (cf31ARRTWPairSubset31 P)) = a :=
    cf31A5AllAerialMixedPair_zeroDirection31 F h ha y hAll j P trivial ht z hz
  have hq : cf31ARRTWPairDirection31 Q (w (cf31ARRTWPairSubset31 Q)) = a :=
    cf31A5AllAerialMixedPair_zeroDirection31 F h ha y hAll j Q trivial ht z hz
  change cf31PhaseMul (cf31ARRTWPairDirection31 P (w (cf31ARRTWPairSubset31 P)))
    (bar (cf31ARRTWPairDirection31 Q (w (cf31ARRTWPairSubset31 Q)))) = (1,0)
  have en : ε ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr (one_ne_zero : (1:ℝ) ≠ 0))
  have hr : 0 < radius ((-ε,0) : ℝ × ℝ) := by
    change 0 < (-ε)*(-ε) + (0:ℝ)*0
    rw [neg_mul_neg,mul_zero,add_zero]
    exact mul_self_pos.mpr en
  have hu : radius a = 1 := cf31UnitPhase_radius _ hr
  rw [hp,hq]
  apply Prod.ext
  · change a.1*a.1-a.2*(-a.2) = 1
    calc
      _ = radius a := by
        change a.1*a.1-a.2*(-a.2) = a.1*a.1+a.2*a.2
        ring
      _ = 1 := hu
  · change a.2*a.1+a.1*(-a.2) = 0
    ring

#print axioms cf31A5AllAerialEscapingCodimPhase_zero31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
