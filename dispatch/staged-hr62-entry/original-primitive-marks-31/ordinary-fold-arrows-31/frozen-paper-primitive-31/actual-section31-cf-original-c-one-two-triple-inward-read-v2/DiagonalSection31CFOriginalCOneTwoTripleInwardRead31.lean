import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoParentPositiveTripleRead31
import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoTripleInwardPath31
import Mathlib.Tactic.FieldSimp

/-! Along the actual inward path toward a triple face, the normalized
native factor cancels the same strictly positive collar scale. The
result keeps all three original slots. Only the scalar extension is
taken at radius zero, never a ratio of two zeros. -/
noncomputable section
open Filter Topology
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

def cf31COneTwoInwardTripleNorm31 (u v r : ℝ) : ℝ :=
  cf31COneTwoTripleRadius31 u (v+r)

def cf31COneTwoInwardTripleCoordinates31 (u v r : ℝ) : ℝ × ℝ :=
  (u/cf31COneTwoInwardTripleNorm31 u v r,(v+r)/cf31COneTwoInwardTripleNorm31 u v r)

theorem cf31COneTwoInwardTripleCoordinates_tendsto31 (u v : ℝ)
    (hv : (2/3:ℝ)*u^2+2*v^2 = 1) :
    Tendsto (cf31COneTwoInwardTripleCoordinates31 u v) (𝓝[>] (0:ℝ)) (𝓝 (u,v)) := by
  let q := cf31COneTwoInwardTripleNorm31 u v
  have e : q 0 = 1 := by
    change Real.sqrt ((2/3:ℝ)*u^2+2*(v+0)^2) = 1
    rw [add_zero,hv,Real.sqrt_one]
  have hc : Continuous q := by
    unfold q cf31COneTwoInwardTripleNorm31 cf31COneTwoTripleRadius31
    exact Real.continuous_sqrt.comp (continuous_const.add
      (continuous_const.mul ((continuous_const.add continuous_id).pow 2)))
  have h₀ : q 0 ≠ 0 := by
    rw [e]
    exact one_ne_zero
  have c₁ : ContinuousAt (fun r : ℝ => u/q r) 0 :=
    continuous_const.continuousAt.div hc.continuousAt h₀
  have c₂ : ContinuousAt (fun r : ℝ => (v+r)/q r) 0 :=
    (continuous_const.add continuous_id).continuousAt.div hc.continuousAt h₀
  have hh : ContinuousAt (cf31COneTwoInwardTripleCoordinates31 u v) 0 := c₁.prodMk c₂
  have he : cf31COneTwoInwardTripleCoordinates31 u v 0 = (u,v) := by
    change (u/q 0,(v+0)/q 0) = _
    rw [e,add_zero,div_one,div_one]
  rw [← he]
  exact hh.continuousWithinAt

theorem cf31COneTwoInwardTripleRead31 (j : Fin 2) (u v r : ℝ) (hr : 0 < r) (hv : 0 ≤ v)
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
    let z := cf31ARRTWOpenEllipsoid31 U (cf31COneTwoTriple31 j)
    let uv := cf31COneTwoInwardTripleCoordinates31 u v r
    z.val (cf31COneTwoTripleUpper31 j) = (uv.1/3,uv.2) ∧
    z.val (cf31COneTwoTripleLower31 j) = (uv.1/3,-uv.2) ∧
    z.val (cf31COneTwoTripleGround31 j) = (-2*uv.1/3,0) := by
  intro s X H D hH U z uv
  let q := cf31COneTwoInwardTripleNorm31 u v r
  have eδ : cf31COneTwoParentDelta31 j X D = r*u := by
    change r*u+s*D/2-s*D/2 = r*u
    exact add_sub_cancel_right _ _
  have eH : H = r*(v+r) := rfl
  have eρ : cf31COneTwoTripleRadius31 (r*u) (r*(v+r)) = r*q := by
    change Real.sqrt ((2/3:ℝ)*(r*u)^2+2*(r*(v+r))^2) =
      r*Real.sqrt ((2/3:ℝ)*u^2+2*(v+r)^2)
    calc
      _ = Real.sqrt (r^2*((2/3:ℝ)*u^2+2*(v+r)^2)) := by
        apply congrArg Real.sqrt
        ring
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg r),Real.sqrt_sq hr.le]
  have hq : q ≠ 0 := (cf31COneTwoTripleRadius_pos31 u (v+r) (add_pos_of_nonneg_of_pos hv hr)).ne'
  have cancel (x : ℝ) : (r*x)/(r*q) = x/q := by
    field_simp [hr.ne',hq] <;> ring
  have h := cf31COneTwoParentPositive_tripleRead31 j X H D hH hD hM
  let δ := cf31COneTwoParentDelta31 j X D
  let ρ := cf31COneTwoTripleRadius31 δ H
  have hρ : ρ = r*q := by
    change cf31COneTwoTripleRadius31 (cf31COneTwoParentDelta31 j X D) H = r*q
    rw [eδ,eH,eρ]
  have cδ : δ / ρ = u/q := by
    change cf31COneTwoParentDelta31 j X D / ρ = u/q
    rw [eδ,hρ,cancel u]
  have cH : H / ρ = (v+r)/q := by rw [hρ,eH,cancel (v+r)]
  change z.val (cf31COneTwoTripleUpper31 j) = (δ/ρ/3,H/ρ) ∧
    z.val (cf31COneTwoTripleLower31 j) = (δ/ρ/3,-(H/ρ)) ∧
    z.val (cf31COneTwoTripleGround31 j) = (-2*(δ/ρ)/3,0) at h
  rw [cδ,cH] at h
  exact h

#print axioms cf31COneTwoInwardTripleCoordinates_tendsto31
#print axioms cf31COneTwoInwardTripleRead31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
