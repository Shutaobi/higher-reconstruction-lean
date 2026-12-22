import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialAmbientZeroPositions31
import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialJointEllipsoidProduct31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWPairEllipsoidDirection31
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! An ordered inside-to-outsider pair uses its own native mixed
retained factor, not the full-factor gap as a temporary direction.
At the true zero scale this mixed pair survives with its literal
real signed direction. The fixed graph's direct and reflected
source pairs will both consume this same statement. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical

variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
variable (ha : 0 < F.aerials.card)
variable (y : (cfRealNearOuter31 F h).X (K:=ℝ))
variable (hAll : F.aerials = Finset.univ)

theorem cf31A5AllAerialMixedPair_zeroDirection31
    (j : {j : Fin m // j ∉ F.grounds}) (p : CFDoubleOpenPair31 b m)
    (hi : cf31A5AllAerialCollarClusterLabel31 F p.val.1)
    (hj : p.val.2 = .inr (.inr j.val))
    (z : cf31A5AllAerialMixedCommonOpen31 F h ha y hAll) (hz : z.val.2 = 0) :
    cf31ARRTWPairDirection31 p
        (cf31A5AllAerialJointEllipsoidProduct31 F h ha y hAll z (cf31ARRTWPairSubset31 p)) =
      cf31UnitPhase (-((-1:ℝ)^F.before),0) := by
  let S := cf31ARRTWPairSubset31 p
  let i := cf31ARRTWPairFirst31 p
  let k := cf31ARRTWPairSecond31 p
  let W := cf31A5AllAerialJointEllipsoidProduct31 F h ha y hAll z S
  let v := cf31A5AllAerialAmbientRawDoubled31 F h ha y hAll z.val
  let C := cf31ARRTWClusterCenter31 S.val v
  let R := cf31ARRTWClusterRadius31 S.val v
  let e : ℝ := (-1:ℝ)^F.before
  let q := cfRealNearCenter31 F h y
  have eZ : z.val = (z.val.1,(0:ℝ)) := Prod.ext rfl hz
  have e₁ : v p.val.1 = (q,0) := by
    change cf31A5AllAerialAmbientRawDoubled31 F h ha y hAll z.val p.val.1 = _
    rw [eZ]
    exact cf31A5AllAerialAmbientRaw_zeroInside31 F h ha y hAll z.val.1 p.val.1 hi
  have e₂ : v p.val.2 = (q+e,0) := by
    change cf31A5AllAerialAmbientRawDoubled31 F h ha y hAll z.val p.val.2 = _
    rw [eZ,hj]
    exact cf31A5AllAerialAmbientRaw_zeroOutside31 F h ha y hAll z.val.1 j
  have hS : ¬ ∀ a ∈ S.val, cf31A5AllAerialCollarClusterLabel31 F a := by
    intro hAllInside
    have hm := hAllInside k.val k.property
    change cf31A5AllAerialCollarClusterLabel31 F p.val.2 at hm
    rw [hj] at hm
    exact j.property hm
  have hR : 0 < R :=
    (cf31A5AllAerialMixedCommonOpen_radius31 (k:=1) F h ha y hAll
      (⟨S,hS⟩ : CF31A5AllAerialMixedRetained31 F)).1 z.val z.property
  have read (a : ↥S.val) : W.val a = R⁻¹ • (v a.val-C) := by
    change (cf31A5AllAerialJointEllipsoidProduct31 F h ha y hAll z S).val a = _
    rw [cf31A5AllAerialJointEllipsoidProduct_at31]
    simp only [cf31A5AllAerialJointRetainedCoordinates31,dif_neg hS]
    rfl
  have hGap : cf31ARRTWPairGap31 p W = R⁻¹ • ((-e,0) : ℝ × ℝ) := by
    change W.val i - W.val k = _
    rw [read i,read k,← smul_sub]
    apply congrArg (fun a : ℝ × ℝ => R⁻¹ • a)
    change (v p.val.1-C) - (v p.val.2-C) = _
    rw [e₁,e₂]
    calc
      _ = ((q,0) : ℝ × ℝ) - (q+e,0) := by abel
      _ = _ := by
        apply Prod.ext
        · change q-(q+e) = -e
          ring
        · exact sub_zero (0:ℝ)
  have he : e ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr (one_ne_zero : (1:ℝ) ≠ 0))
  have hp : 0 < radius ((-e,0) : ℝ × ℝ) := by
    change 0 < (-e)*(-e) + (0:ℝ)*0
    rw [neg_mul_neg,mul_zero,add_zero]
    exact mul_self_pos.mpr he
  change cf31ARRTWPairDirection31 p W = cf31UnitPhase (-e,0)
  rw [cf31ARRTWPairDirection_unit31,hGap]
  exact cf31UnitPhase_pos_smul R⁻¹ (inv_pos.mpr hR) _ hp

#print axioms cf31A5AllAerialMixedPair_zeroDirection31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
