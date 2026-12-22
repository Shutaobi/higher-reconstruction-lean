import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialUnqualifiedDoubledMixed31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWPairEllipsoidDirection31

/-! The graph-independent actual S₂ collar has the same publisher
two-label factor for an escaping edge: the original source plus,
its reflection, and the exact original exterior real target. At
zero radius these two (distinct) retained pairs inherit the same
horizontal gap. This input is no longer vacuous under Clean;
no hypothesis demands that the arc survive as an inner arc. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical

variable {b m : ℕ} {G : Codim b m} (F : RealFace G)
variable (ha : 0 < F.aerials.card) (hAll : F.aerials = Finset.univ)

theorem cf31A5OriginalUnqualifiedMixedPairRadius_zero_pos31
    (hTwo : m-F.grounds.card+1 = 2)
    (x : CF31A5InnerAmbient31 F) (p : CFDoubleOpenPair31 b m)
    (hi : cf31A5AllAerialCollarClusterLabel31 F p.val.1)
    (j : {j : Fin m // j ∉ F.grounds}) (hj : p.val.2 = .inr (.inr j.val)) :
    0 < cf31ARRTWClusterRadius31 (cf31ARRTWPairSubset31 p).val
      (cf31A5OriginalUnqualifiedRawDoubled31 F ha hAll (x,(0:ℝ))) := by
  let S := cf31ARRTWPairSubset31 p
  let i := cf31ARRTWPairFirst31 p
  let k := cf31ARRTWPairSecond31 p
  have hj' : .inr (.inr j.val) ∈ S.val := hj ▸ k.property
  exact cf31A5OriginalUnqualifiedMixedRadius_zero_pos31 F ha hAll hTwo x S i hi j hj'

theorem cf31A5OriginalUnqualifiedMixedPairGap_zero31
    (hTwo : m-F.grounds.card+1 = 2)
    (x : CF31A5InnerAmbient31 F) (p : CFDoubleOpenPair31 b m)
    (hi : cf31A5AllAerialCollarClusterLabel31 F p.val.1)
    (j : {j : Fin m // j ∉ F.grounds}) (hj : p.val.2 = .inr (.inr j.val)) :
    let v := cf31A5OriginalUnqualifiedRawDoubled31 F ha hAll (x,(0:ℝ))
    v p.val.1 - v p.val.2 = (-((-1:ℝ)^F.before),0) := by
  intro v
  have h₁ : v p.val.1 = (((cfRealExactGroundMark31 F).val : ℝ),(0:ℝ)) :=
    cf31A5OriginalUnqualifiedRawDoubled_insideZero31 F ha hAll x p.val.1 hi
  have h₂ : v p.val.2 = (((cfRealExactGroundOutside31 F j).val : ℝ),(0:ℝ)) := by
    rw [hj]
    exact cf31A5OriginalUnqualifiedRawDoubled_outsideRead31 F ha hAll (x,(0:ℝ)) j
  rw [h₁,h₂]
  apply Prod.ext
  · change ((cfRealExactGroundMark31 F).val : ℝ) -
      ((cfRealExactGroundOutside31 F j).val : ℝ) = _
    rw [← neg_sub,cf31A5OriginalTwoGround_signedGap31 F hTwo j]
  · exact sub_zero (0:ℝ)

#print axioms cf31A5OriginalUnqualifiedMixedPairRadius_zero_pos31
#print axioms cf31A5OriginalUnqualifiedMixedPairGap_zero31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
