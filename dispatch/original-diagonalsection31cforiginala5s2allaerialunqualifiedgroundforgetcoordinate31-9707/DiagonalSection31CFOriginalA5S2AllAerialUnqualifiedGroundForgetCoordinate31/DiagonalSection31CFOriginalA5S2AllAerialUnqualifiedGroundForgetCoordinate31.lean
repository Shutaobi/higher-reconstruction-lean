import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialUnqualifiedRawSmooth31
import HigherReconstruction.DiagonalSection31CFOriginalA5RealTwoGroundWithoutClean31
import Mathlib.Tactic.NormNum

/-! The actual signed reciprocal chart coordinate of the original
one-upper/one-ground forgetful map. The original outer point keeps
its rank. The first positive real denominator remains 1 at r=0,
and the normal read is smooth there, without dividing by r or
using a phase identifiability claim. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration Topology

variable {b m : ℕ} {G : Codim b m} (F : RealFace G)
variable (ha : 0 < F.aerials.card) (hAll : F.aerials = Finset.univ)

def cf31A5UnqualifiedGroundForgetGap31
    (i : Fin (b+1)) (j : {j : Fin m // j ∉ F.grounds}) (z : CF31A5PositiveAmbient31 F) : ℝ :=
  (-1:ℝ)^F.before *
    ((cf31A5OriginalUnqualifiedRawDoubled31 F ha hAll z (.inr (.inr j.val))).1 -
      (cf31A5OriginalUnqualifiedRawDoubled31 F ha hAll z (.inl i)).1)

def cf31A5UnqualifiedGroundForgetDomain31
    (i : Fin (b+1)) (j : {j : Fin m // j ∉ F.grounds}) : Set (CF31A5PositiveAmbient31 F) :=
  {z | 0 < cf31A5UnqualifiedGroundForgetGap31 F ha hAll i j z}

def cf31A5UnqualifiedGroundForgetNormal31
    (i : Fin (b+1)) (j : {j : Fin m // j ∉ F.grounds}) (z : CF31A5PositiveAmbient31 F) : ℝ :=
  (cf31A5OriginalUnqualifiedRawDoubled31 F ha hAll z (.inl i)).2 /
    cf31A5UnqualifiedGroundForgetGap31 F ha hAll i j z

private theorem cf31A5UnqualifiedGroundForgetGap_contDiff31 {k : WithTop ℕ∞}
    (i : Fin (b+1)) (j : {j : Fin m // j ∉ F.grounds}) :
    ContDiff ℝ k (cf31A5UnqualifiedGroundForgetGap31 F ha hAll i j) :=
  contDiff_const.mul ((cf31A5OriginalUnqualifiedRawDoubled_contDiff31 F ha hAll (.inr (.inr j.val))).fst.sub
    (cf31A5OriginalUnqualifiedRawDoubled_contDiff31 F ha hAll (.inl i)).fst)

theorem cf31A5UnqualifiedGroundForgetDomain_isOpen31
    (i : Fin (b+1)) (j : {j : Fin m // j ∉ F.grounds}) :
    IsOpen (cf31A5UnqualifiedGroundForgetDomain31 F ha hAll i j) :=
  isOpen_Ioi.preimage (cf31A5UnqualifiedGroundForgetGap_contDiff31 (k:=1) F ha hAll i j).continuous

theorem cf31A5UnqualifiedGroundForgetGap_zero31 (hTwo : m-F.grounds.card+1 = 2)
    (i : Fin (b+1)) (j : {j : Fin m // j ∉ F.grounds}) (x : CF31A5InnerAmbient31 F) :
    cf31A5UnqualifiedGroundForgetGap31 F ha hAll i j (x,(0:ℝ)) = 1 := by
  unfold cf31A5UnqualifiedGroundForgetGap31
  rw [cf31A5OriginalUnqualifiedRawDoubled_outsideRead31 F ha hAll (x,(0:ℝ)) j,
    cf31A5OriginalUnqualifiedRawDoubled_insideZero31 F ha hAll x (.inl i) trivial]
  change (-1:ℝ)^F.before *
    (((cfRealExactGroundOutside31 F j).val : ℝ)-((cfRealExactGroundMark31 F).val : ℝ)) = 1
  rw [cf31A5OriginalTwoGround_signedGap31 F hTwo j, ← pow_two, ← pow_mul,
    Nat.mul_comm F.before 2, pow_mul]
  norm_num

theorem cf31A5UnqualifiedGroundForgetNormal_zero31
    (i : Fin (b+1)) (j : {j : Fin m // j ∉ F.grounds}) (x : CF31A5InnerAmbient31 F) :
    cf31A5UnqualifiedGroundForgetNormal31 F ha hAll i j (x,(0:ℝ)) = 0 := by
  unfold cf31A5UnqualifiedGroundForgetNormal31
  rw [cf31A5OriginalUnqualifiedRawDoubled_insideZero31 F ha hAll x (.inl i) trivial]
  exact zero_div _

theorem cf31A5UnqualifiedGroundForgetNormal_contDiffOn31 {k : WithTop ℕ∞}
    (i : Fin (b+1)) (j : {j : Fin m // j ∉ F.grounds}) :
    ContDiffOn ℝ k (cf31A5UnqualifiedGroundForgetNormal31 F ha hAll i j)
      (cf31A5UnqualifiedGroundForgetDomain31 F ha hAll i j) := by
  let O := cf31A5UnqualifiedGroundForgetDomain31 F ha hAll i j
  have hn (z : CF31A5PositiveAmbient31 F) (hz : z ∈ O) :
      cf31A5UnqualifiedGroundForgetGap31 F ha hAll i j z ≠ 0 :=
    (show 0 < cf31A5UnqualifiedGroundForgetGap31 F ha hAll i j z from hz).ne'
  exact ((cf31A5OriginalUnqualifiedRawDoubled_contDiff31 F ha hAll (.inl i)).snd.contDiffOn).fun_div
    (cf31A5UnqualifiedGroundForgetGap_contDiff31 F ha hAll i j).contDiffOn hn

theorem cf31A5UnqualifiedGroundForgetNormal_inward_pos31
    (i : Fin (b+1)) (j : {j : Fin m // j ∉ F.grounds})
    (z : cf31A5OriginalUnqualifiedGapOpen31 F) (hr : 0 < z.val.2)
    (hz : z.val ∈ cf31A5UnqualifiedGroundForgetDomain31 F ha hAll i j) :
    0 < cf31A5UnqualifiedGroundForgetNormal31 F ha hAll i j z.val := by
  have h := cf31A5OriginalUnqualifiedRawDoubled_inwardRead31 F ha hAll z hr
  have hi : 0 < (cf31A5OriginalUnqualifiedRawDoubled31 F ha hAll z.val (.inl i)).2 := by
    rw [h]
    exact (cf31A5OriginalUnqualifiedInwardConfig31 F ha hAll z hr).positive i
  exact div_pos hi hz

#print axioms cf31A5UnqualifiedGroundForgetDomain_isOpen31
#print axioms cf31A5UnqualifiedGroundForgetGap_zero31
#print axioms cf31A5UnqualifiedGroundForgetNormal_zero31
#print axioms cf31A5UnqualifiedGroundForgetNormal_contDiffOn31
#print axioms cf31A5UnqualifiedGroundForgetNormal_inward_pos31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
