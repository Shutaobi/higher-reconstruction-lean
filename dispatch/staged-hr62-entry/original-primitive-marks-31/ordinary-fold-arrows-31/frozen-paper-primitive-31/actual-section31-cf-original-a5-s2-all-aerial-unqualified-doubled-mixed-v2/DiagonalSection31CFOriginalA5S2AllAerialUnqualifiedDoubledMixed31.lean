import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialUnqualifiedRawDoubled31
import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialUnqualifiedGapOpen31
import HigherReconstruction.DiagonalSection31CFOriginalA5RealTwoGroundWithoutClean31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWRetainedGraftFactor31

/-! The same no-Clean collar reads the genuine open doubled points
on its inward half. A genuinely mixed native retained subset
keeps positive radius on the zero-normal face, by an actual
inside label and an actual distinct outside ground. No smooth
atlas conclusion is assumed. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical

variable {b m : ℕ} {G : Codim b m} (F : RealFace G)
variable (ha : 0 < F.aerials.card) (hAll : F.aerials = Finset.univ)

theorem cf31A5OriginalUnqualifiedRawDoubled_inwardRead31
    (z : cf31A5OriginalUnqualifiedGapOpen31 F) (hr : 0 < z.val.2) :
    cf31A5OriginalUnqualifiedRawDoubled31 F ha hAll z.val =
      cf31DoubleOpenPoint (cf31A5OriginalUnqualifiedInwardConfig31 F ha hAll z hr) := by
  funext i
  rcases i with i | (i | i) <;> rfl

theorem cf31A5OriginalUnqualifiedRawDoubled_insideZero31
    (x : CF31A5InnerAmbient31 F) (i : CFDoubleLabels31 b m)
    (hi : cf31A5AllAerialCollarClusterLabel31 F i) :
    cf31A5OriginalUnqualifiedRawDoubled31 F ha hAll (x,(0:ℝ)) i =
      (((cfRealExactGroundMark31 F).val : ℝ),(0:ℝ)) := by
  let c : ℝ × ℝ := (((cfRealExactGroundMark31 F).val : ℝ),(0:ℝ))
  rcases i with i | (i | i)
  · exact cf31A5OriginalUnqualifiedInside_zero31 F ha hAll x (.inl i)
      (by rw [hAll]; exact Finset.mem_univ _)
  · have e := cf31A5OriginalUnqualifiedInside_zero31 F ha hAll x (.inl i)
      (by rw [hAll]; exact Finset.mem_univ _)
    change bar (cf31A5OriginalUnqualifiedParentPoint31 F ha hAll x 0 (.inl i)) = c
    rw [e]
    change bar c = c
    exact Prod.ext rfl (neg_zero)
  · change ((cf31A5OriginalUnqualifiedParentPoint31 F ha hAll x 0 (.inr i)).1,0) = c
    rw [cf31A5OriginalUnqualifiedInside_zero31 F ha hAll x (.inr i) hi]
    rfl

theorem cf31A5OriginalUnqualifiedRawDoubled_outsideRead31
    (z : CF31A5PositiveAmbient31 F) (j : {j : Fin m // j ∉ F.grounds}) :
    cf31A5OriginalUnqualifiedRawDoubled31 F ha hAll z (.inr (.inr j.val)) =
      (((cfRealExactGroundOutside31 F j).val : ℝ),(0:ℝ)) := by
  change ((cf31A5OriginalUnqualifiedParentPoint31 F ha hAll z.1 z.2 (.inr j.val)).1,0) = _
  rw [cf31A5OriginalUnqualifiedOutsideGround31 F ha hAll z.1 z.2 j]

theorem cf31A5OriginalUnqualifiedMixedRadius_zero_pos31
    (hTwo : m-F.grounds.card+1 = 2)
    (x : CF31A5InnerAmbient31 F) (S : CF31ARRTWRetainedSubset31 b m)
    (i : ↥S.val) (hi : cf31A5AllAerialCollarClusterLabel31 F i.val)
    (j : {j : Fin m // j ∉ F.grounds}) (hj : .inr (.inr j.val) ∈ S.val) :
    0 < cf31ARRTWClusterRadius31 S.val (cf31A5OriginalUnqualifiedRawDoubled31 F ha hAll (x,(0:ℝ))) := by
  let v := cf31A5OriginalUnqualifiedRawDoubled31 F ha hAll (x,(0:ℝ))
  apply cf31ARRTWLeafClusterRadius_pos31 S v ⟨.inr (.inr j.val),hj⟩ i
  change v (.inr (.inr j.val)) ≠ v i.val
  rw [show v (.inr (.inr j.val)) = (((cfRealExactGroundOutside31 F j).val : ℝ),(0:ℝ)) from
      cf31A5OriginalUnqualifiedRawDoubled_outsideRead31 F ha hAll (x,(0:ℝ)) j,
    show v i.val = (((cfRealExactGroundMark31 F).val : ℝ),(0:ℝ)) from
      cf31A5OriginalUnqualifiedRawDoubled_insideZero31 F ha hAll x i.val hi]
  intro e
  have h := congrArg (fun p : ℝ × ℝ => p.1) e
  exact (cf31A5OriginalTwoGround_exactRanks31 F hTwo j).2.2 (Nat.cast_inj.mp h)

#print axioms cf31A5OriginalUnqualifiedRawDoubled_inwardRead31
#print axioms cf31A5OriginalUnqualifiedRawDoubled_insideZero31
#print axioms cf31A5OriginalUnqualifiedRawDoubled_outsideRead31
#print axioms cf31A5OriginalUnqualifiedMixedRadius_zero_pos31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
