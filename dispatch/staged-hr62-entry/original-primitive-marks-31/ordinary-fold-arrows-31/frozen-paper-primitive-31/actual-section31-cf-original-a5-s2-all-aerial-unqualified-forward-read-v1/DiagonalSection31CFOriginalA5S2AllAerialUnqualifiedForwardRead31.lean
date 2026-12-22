import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialUnqualifiedInnerRead31
import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialUnqualifiedFullRead31
import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialUnqualifiedInwardInverse31

/-! Forward then inverse on the entire signed original dirty
collar. The forward uses the native all-retained normalized tuple,
and the inverse is precisely the old two marked factor read. The
target belongs to the very same original relative-open chart domain. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration Topology

variable {b m : ℕ} {G : Codim b m} (F : RealFace G)
variable (ha : 0 < F.aerials.card) (hAll : F.aerials = Finset.univ)

theorem cf31A5AllAerialUnqualifiedInverse_forwardRead31
    (hTwo : m-F.grounds.card+1 = 2)
    (j : {j : Fin m // j ∉ F.grounds})
    (z : cf31A5AllAerialUnqualifiedCommonOpen31 F ha hAll) :
    let w := cf31A5AllAerialUnqualifiedEllipsoidProduct31 F ha hAll z
    w ∈ cf31A5AllAerialUnqualifiedInverseOpen31 F ha hAll j ∧
      cf31A5AllAerialJointInverseCoordinates31 F ha j w = z.val := by
  intro w
  let B := cf31A5AllAerialInnerBlock31 F
  let S := cf31A5AllAerialFullRetained31 b m
  let p := cf31A5AllAerialFullFirst31 b m
  let q := cf31A5AllAerialFullOutside31 (b:=b) j.val
  let wB := cf31A5AllAerialUnqualifiedRetainedCoordinates31 F ha hAll B z.val
  let wS := cf31A5AllAerialUnqualifiedRetainedCoordinates31 F ha hAll S z.val
  let R := cf31ARRTWClusterRadius31 S.val (cf31A5OriginalUnqualifiedRawDoubled31 F ha hAll z.val)
  let e : ℝ := (-1:ℝ)^F.before
  have eB : (w B).val = wB := by
    funext i
    exact cf31A5AllAerialUnqualifiedEllipsoidProduct_at31 F ha hAll z B i
  have eS : (w S).val = wS := by
    funext i
    exact cf31A5AllAerialUnqualifiedEllipsoidProduct_at31 F ha hAll z S i
  obtain ⟨hB,hx⟩ := cf31A5AllAerialUnqualifiedInnerRead31 F ha hAll z
  obtain ⟨hR,_hH,hD⟩ := cf31A5AllAerialUnqualifiedFull_normalReads31 F ha hAll hTwo j z
  change 0 < R at hR
  change (wS q).1 - (wS p).1 = e/R at hD
  have hI : 0 < cf31A5AllAerialInverseInnerHeight31 F ha w := by
    change 0 < ((w B).val (cf31A5AllAerialInnerBlockFirst31 F ha)).2
    rw [eB]
    exact hB
  have hG : 0 < e * cf31A5AllAerialInverseFullGap31 (b:=b) j.val w := by
    have he : e ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr (one_ne_zero : (1:ℝ) ≠ 0))
    change 0 < e * (((w S).val q).1 - ((w S).val p).1)
    calc
      0 < e^2/R := div_pos (sq_pos_of_ne_zero he) hR
      _ = _ := by rw [eS,hD,pow_two,mul_div_assoc]
  have hr : cf31A5AllAerialJointInverseCoordinates31 F ha j w = z.val := by
    apply Prod.ext
    · change cf31A5AllAerialInnerBlockRead31 F ha (w B).val = z.val.1
      rw [eB]
      exact hx
    · change e * (((w S).val p).2 / (((w S).val q).1 - ((w S).val p).1)) = z.val.2
      rw [eS]
      exact (cf31A5AllAerialUnqualifiedFull_normalRecover31 F ha hAll hTwo j z).2
  refine ⟨⟨⟨hI,hG⟩,?_⟩,hr⟩
  change cf31A5AllAerialJointInverseCoordinates31 F ha j w ∈
    cf31A5AllAerialUnqualifiedCommonOpen31 F ha hAll
  rw [hr]
  exact z.property

#print axioms cf31A5AllAerialUnqualifiedInverse_forwardRead31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
