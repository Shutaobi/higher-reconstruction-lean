import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoTripleInwardRead31

/-! Along the same literal inward germ of one invariant triple, the
other retained triple has a nonzero normalization at the boundary.
It is not another resolution of the vanishing side: both are evaluated
on the single parent configuration on the original four labels. -/
noncomputable section
open Filter Topology
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

theorem cf31COneTwoGroundSide_square31 (j : Fin 2) :
    (cf31COneTwoGroundSide31 j)^2 = 1 := by
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · norm_num [cf31COneTwoGroundSide31]
  · norm_num [cf31COneTwoGroundSide31]

private theorem cf31COneTwoGroundSide_opposite31 (j k : Fin 2) (hjk : j ≠ k) :
    cf31COneTwoGroundSide31 k = -cf31COneTwoGroundSide31 j := by
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · have hk : k = 1 := by omega
    subst k
    norm_num [cf31COneTwoGroundSide31]
  · have hk : k = 0 := by omega
    subst k
    norm_num [cf31COneTwoGroundSide31]

def cf31COneTwoInwardOppositeDelta31 (j k : Fin 2) (u v r : ℝ) : ℝ :=
  let s := cf31COneTwoGroundSide31 j
  cf31COneTwoParentDelta31 k (cf31COneTwoInwardX31 s u v r)
    (cf31COneTwoInwardGroundGap31 s u v r)

def cf31COneTwoInwardOppositeNorm31 (j k : Fin 2) (u v r : ℝ) : ℝ :=
  cf31COneTwoTripleRadius31 (cf31COneTwoInwardOppositeDelta31 j k u v r)
    (cf31COneTwoInwardHeight31 v r)

def cf31COneTwoInwardOppositeCoordinates31 (j k : Fin 2) (u v r : ℝ) : ℝ × ℝ :=
  let q := cf31COneTwoInwardOppositeNorm31 j k u v r
  (cf31COneTwoInwardOppositeDelta31 j k u v r/q, cf31COneTwoInwardHeight31 v r/q)

private theorem cf31COneTwoInwardOppositeDelta_read31 (j k : Fin 2) (hjk : j ≠ k) (u v : ℝ) :
    cf31COneTwoInwardOppositeDelta31 j k u v = fun r =>
      r*u+cf31COneTwoGroundSide31 j*
        cf31COneTwoInwardGroundGap31 (cf31COneTwoGroundSide31 j) u v r := by
  funext r
  let s := cf31COneTwoGroundSide31 j
  let D := cf31COneTwoInwardGroundGap31 s u v r
  change r*u+s*D/2-cf31COneTwoGroundSide31 k*D/2 = r*u+s*D
  rw [cf31COneTwoGroundSide_opposite31 j k hjk]
  ring

theorem cf31COneTwoInwardOppositeNorm_zero31 (j k : Fin 2) (hjk : j ≠ k) (u v : ℝ) :
    cf31COneTwoInwardOppositeNorm31 j k u v 0 = Real.sqrt (8/9:ℝ) := by
  let s := cf31COneTwoGroundSide31 j
  have ed : cf31COneTwoInwardOppositeDelta31 j k u v 0 =
      s*cf31COneTwoTripleFaceGroundGap31 := by
    rw [cf31COneTwoInwardOppositeDelta_read31 j k hjk u v]
    change 0*u+s*cf31COneTwoInwardGroundGap31 s u v 0 = _
    rw [cf31COneTwoInwardGroundGap_zero31,zero_mul,zero_add]
  change Real.sqrt ((2/3:ℝ)*(cf31COneTwoInwardOppositeDelta31 j k u v 0)^2 +
    2*(0*(v+0))^2) = _
  apply congrArg Real.sqrt
  rw [ed,mul_pow,show s^2 = 1 from cf31COneTwoGroundSide_square31 j,
    cf31COneTwoTripleFaceGroundGap_sq31]
  norm_num

theorem cf31COneTwoInwardOppositeCoordinates_tendsto31 (j k : Fin 2) (hjk : j ≠ k) (u v : ℝ) :
    Tendsto (cf31COneTwoInwardOppositeCoordinates31 j k u v) (𝓝[>] (0:ℝ))
      (𝓝 (cf31COneTwoGroundSide31 j*cf31COneTwoTripleFaceGroundGap31 / Real.sqrt (8/9:ℝ),(0:ℝ))) := by
  let s := cf31COneTwoGroundSide31 j
  let δ := cf31COneTwoInwardOppositeDelta31 j k u v
  let h := cf31COneTwoInwardHeight31 v
  let q := cf31COneTwoInwardOppositeNorm31 j k u v
  have hd : Continuous δ := by
    unfold δ
    rw [cf31COneTwoInwardOppositeDelta_read31 j k hjk u v]
    exact (continuous_id.mul continuous_const).add
      (continuous_const.mul (cf31COneTwoInwardGroundGap_continuous31 s u v))
  have hh : Continuous h := continuous_id.mul (continuous_const.add continuous_id)
  have hq : Continuous q := Real.continuous_sqrt.comp
    ((continuous_const.mul (hd.pow 2)).add (continuous_const.mul (hh.pow 2)))
  have eq : q 0 = Real.sqrt (8/9:ℝ) := cf31COneTwoInwardOppositeNorm_zero31 j k hjk u v
  have hn : q 0 ≠ 0 := by
    rw [eq]
    exact (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hc : ContinuousAt (cf31COneTwoInwardOppositeCoordinates31 j k u v) 0 :=
    (hd.continuousAt.div hq.continuousAt hn).prodMk (hh.continuousAt.div hq.continuousAt hn)
  have ep : cf31COneTwoInwardOppositeCoordinates31 j k u v 0 =
      (s*cf31COneTwoTripleFaceGroundGap31/Real.sqrt (8/9:ℝ),(0:ℝ)) := by
    change (δ 0/q 0,h 0/q 0) = _
    have ed : δ 0 = s*cf31COneTwoTripleFaceGroundGap31 := by
      unfold δ
      rw [cf31COneTwoInwardOppositeDelta_read31 j k hjk u v]
      change 0*u+s*cf31COneTwoInwardGroundGap31 s u v 0 = _
      rw [cf31COneTwoInwardGroundGap_zero31,zero_mul,zero_add]
    have eh : h 0 = 0 := zero_mul _
    rw [ed,eh,eq,zero_div]
  rw [← ep]
  exact hc.continuousWithinAt

theorem cf31COneTwoInwardOppositeTripleRead31 (j k : Fin 2) (u v r : ℝ) (hr : 0 < r) (hv : 0 ≤ v)
    (hD : 0 < cf31COneTwoInwardGroundGap31 (cf31COneTwoGroundSide31 j) u v r)
    (hM : (cf31COneTwoInwardX31 (cf31COneTwoGroundSide31 j) u v r)^2+
      2*(cf31COneTwoInwardHeight31 v r)^2+
      (cf31COneTwoInwardGroundGap31 (cf31COneTwoGroundSide31 j) u v r)^2/2 = 1) :
    let s := cf31COneTwoGroundSide31 j
    let X := cf31COneTwoInwardX31 s u v r
    let H := cf31COneTwoInwardHeight31 v r
    let D := cf31COneTwoInwardGroundGap31 s u v r
    let hH : 0 < H := mul_pos hr (add_pos_of_nonneg_of_pos hv hr)
    let U := cf31COneTwoParentPositiveConfig31 X H D hH hD
    let z := cf31ARRTWOpenEllipsoid31 U (cf31COneTwoTriple31 k)
    let uv := cf31COneTwoInwardOppositeCoordinates31 j k u v r
    z.val (cf31COneTwoTripleUpper31 k) = (uv.1/3,uv.2) ∧
    z.val (cf31COneTwoTripleLower31 k) = (uv.1/3,-uv.2) ∧
    z.val (cf31COneTwoTripleGround31 k) = (-2*uv.1/3,0) := by
  intro s X H D hH U z uv
  exact cf31COneTwoParentPositive_tripleRead31 k X H D hH hD hM

#print axioms cf31COneTwoInwardOppositeNorm_zero31
#print axioms cf31COneTwoInwardOppositeCoordinates_tendsto31
#print axioms cf31COneTwoInwardOppositeTripleRead31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
