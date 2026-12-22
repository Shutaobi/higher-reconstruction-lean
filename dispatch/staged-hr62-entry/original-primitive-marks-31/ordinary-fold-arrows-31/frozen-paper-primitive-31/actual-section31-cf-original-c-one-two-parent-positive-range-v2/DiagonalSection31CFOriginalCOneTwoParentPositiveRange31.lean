import HigherReconstruction.DiagonalSection31CFOriginalARRTWWholeFactorInjective31
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Actual inward representative of the original ordered chamber from
the strict part of its whole moment-one parent. It is read without
another affine rescaling in the native full retained factor, on the
same four labels. No proposed compact range is assumed. -/
noncomputable section
open scoped BigOperators
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

def cf31COneTwoParentRawGround31 (X D : ℝ) (j : Fin 2) : ℝ :=
  -X/2 + (2*(j.val : ℝ)-1)*D/2

private theorem cf31COneTwoParentRawGround_zero31 (X D : ℝ) :
    cf31COneTwoParentRawGround31 X D 0 = -X/2-D/2 := by
  unfold cf31COneTwoParentRawGround31
  have e : ((0 : Fin 2).val : ℝ) = 0 := by
    norm_num
  rw [e]
  ring

private theorem cf31COneTwoParentRawGround_one31 (X D : ℝ) :
    cf31COneTwoParentRawGround31 X D 1 = -X/2+D/2 := by
  unfold cf31COneTwoParentRawGround31
  have e : ((1 : Fin 2).val : ℝ) = 1 := by
    norm_num
  rw [e]
  ring

def cf31COneTwoParentPositiveConfig31 (X H D : ℝ) (hH : 0 < H) (hD : 0 < D) :
    CFConfPlus31 ℝ 0 2 where
  air := fun _ => (X/2,H)
  real := cf31COneTwoParentRawGround31 X D
  positive := fun _ => hH
  distinct := fun i j _ => Fin.ext (by omega)
  ordered := by
    intro i j e
    have h : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr e
    have hp : 0 < ((j.val : ℝ) - (i.val : ℝ))*D := mul_pos (sub_pos.mpr h) hD
    change -X/2 + (2*(i.val : ℝ)-1)*D/2 < -X/2 + (2*(j.val : ℝ)-1)*D/2
    nlinarith only [hp]

private theorem cf31COneTwoParentPositiveSum31 (X H D : ℝ) (hH : 0 < H) (hD : 0 < D)
    (f : ℝ × ℝ → ℝ) :
    let U := cf31COneTwoParentPositiveConfig31 X H D hH hD
    (∑ i : CFDoubleLabels31 0 2, f (cf31DoubleOpenPoint U i)) =
      f (X/2,H)+(f (X/2,-H)+(f (-X/2-D/2,0)+f (-X/2+D/2,0))) := by
  intro U
  change (∑ i : Fin 1 ⊕ (Fin 1 ⊕ Fin 2), f (cf31DoubleOpenPoint U i)) = _
  simp only [Fintype.sum_sum_type,Fin.sum_univ_one,Fin.sum_univ_two]
  change f (X/2,H) + (f (X/2,-H) + (f (cf31COneTwoParentRawGround31 X D 0,0) +
    f (cf31COneTwoParentRawGround31 X D 1,0))) = _
  rw [cf31COneTwoParentRawGround_zero31,cf31COneTwoParentRawGround_one31]

theorem cf31COneTwoParentPositiveGauge31 (X H D : ℝ) (hH : 0 < H) (hD : 0 < D)
    (hM : X^2+2*H^2+D^2/2 = 1) :
    let U := cf31COneTwoParentPositiveConfig31 X H D hH hD
    cf31ARRTWOpenMean U = 0 ∧ cf31ARRTWOpenScale U = 1 := by
  intro U
  have e : (∑ i : CFDoubleLabels31 0 2, (cf31DoubleOpenPoint U i).1) = 0 := by
    refine (cf31COneTwoParentPositiveSum31 X H D hH hD Prod.fst).trans ?_
    change X/2+(X/2+((-X/2-D/2)+(-X/2+D/2))) = 0
    ring
  have z : cf31ARRTWOpenMean U = 0 := by
    unfold cf31ARRTWOpenMean
    rw [e,zero_div]
  have q : cf31ARRTWOpenSqMoment U = 1 := by
    unfold cf31ARRTWOpenSqMoment
    rw [z]
    simp only [sub_zero]
    refine (cf31COneTwoParentPositiveSum31 X H D hH hD (fun x => x.1^2+x.2^2)).trans ?_
    change ((X/2)^2+H^2)+(((X/2)^2+(-H)^2)+
      (((-X/2-D/2)^2+0^2)+((-X/2+D/2)^2+0^2))) = 1
    nlinarith only [hM]
  refine ⟨z,?_⟩
  rw [cf31ARRTWOpenScale,q,Real.sqrt_one,inv_one]

theorem cf31COneTwoParentPositive_wholeRead31 (X H D : ℝ) (hH : 0 < H) (hD : 0 < D)
    (hM : X^2+2*H^2+D^2/2 = 1) (i : CFDoubleLabels31 0 2) :
    let U := cf31COneTwoParentPositiveConfig31 X H D hH hD
    (cf31ARRTWOpenEllipsoid31 U (cf31ARRTWWholeRetained31 0 2)).val
      ⟨i,Finset.mem_univ _⟩ = cf31DoubleOpenPoint U i := by
  intro U
  have h := cf31COneTwoParentPositiveGauge31 X H D hH hD hM
  refine (cf31ARRTWOpenEllipsoid_wholeRead31 U i).trans ?_
  rw [cf31ARRTWOpenCentred_point31,h.1,h.2,sub_zero,one_mul,one_mul]

#print axioms cf31COneTwoParentPositiveConfig31
#print axioms cf31COneTwoParentPositiveGauge31
#print axioms cf31COneTwoParentPositive_wholeRead31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
