import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialFullNormalRecover31
import Mathlib.Tactic.Ring

/-! Native full-factor affine read on every original ordered open
configuration. The reference first upper height and the horizontal
outside-ground gap are multiplied by exactly the same positive
full radius inverse. This is the inward side of the normal
coordinate, with no compactification hypothesis. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open scoped BigOperators

variable {b m : ℕ}

theorem cf31A5AllAerialFullOpen_normalReads31 (U : CFConfPlus31 ℝ b m) (j : Fin m) :
    let S := cf31A5AllAerialFullRetained31 b m
    let w := (cf31ARRTWOpenEllipsoid31 U S).val
    let R := cf31ARRTWClusterRadius31 S.val (cf31DoubleOpenPoint U)
    0 < R ∧ (w (cf31A5AllAerialFullFirst31 b m)).2 = (U.air 0).2/R ∧
      (w (cf31A5AllAerialFullOutside31 (b:=b) j)).1 -
        (w (cf31A5AllAerialFullFirst31 b m)).1 = (U.real j-(U.air 0).1)/R := by
  intro S w R
  let z := cf31DoubleOpenPoint U
  let a := cf31ARRTWClusterCenter31 S.val z
  have hR : 0 < R :=
    cf31ARRTWClusterRadius_pos31 S.val S.property z (cf31DoubleOpenPoint_injective U)
  have hm : (∑ p : CFDoubleLabels31 b m, (z p).2) = 0 := by
    simp only [Fintype.sum_sum_type]
    change (∑ i : Fin (b+1), (U.air i).2) +
      ((∑ i : Fin (b+1), -(U.air i).2)+(∑ _ : Fin m, (0:ℝ))) = 0
    rw [Finset.sum_const_zero,add_zero,Finset.sum_neg_distrib,add_neg_cancel]
  have ha₂ : a.2 = 0 := by
    change (∑ p : CFDoubleLabels31 b m, (z p).2) /
      ((Finset.univ : Finset (CFDoubleLabels31 b m)).card : ℝ) = 0
    rw [hm,zero_div]
  have hw (i : ↥S.val) : w i = cf31ARRTWClusterShape31 S.val z i.val :=
    cf31ARRTWOpenEllipsoid_rawRead31 U S i
  refine ⟨hR,?_,?_⟩
  · rw [hw]
    change R⁻¹*((U.air 0).2-a.2) = (U.air 0).2/R
    rw [ha₂,sub_zero]
    exact (mul_comm _ _).trans (div_eq_mul_inv _ _).symm
  · rw [hw,hw]
    change R⁻¹*(U.real j-a.1)-R⁻¹*((U.air 0).1-a.1) = (U.real j-(U.air 0).1)/R
    calc
      _ = R⁻¹*(U.real j-(U.air 0).1) := by ring
      _ = _ := (mul_comm _ _).trans (div_eq_mul_inv _ _).symm

#print axioms cf31A5AllAerialFullOpen_normalReads31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
