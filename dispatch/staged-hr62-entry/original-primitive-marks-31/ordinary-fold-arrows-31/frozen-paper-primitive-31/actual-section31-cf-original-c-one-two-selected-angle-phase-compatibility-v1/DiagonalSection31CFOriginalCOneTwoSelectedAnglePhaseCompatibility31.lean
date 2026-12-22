import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoTripleAngleChart31
import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoTripleLocalPhase31
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Exact smooth phase reads across the two included faces of the
original invariant-triple corner. An extending function is constructed
for the same native edge by its algebraic half-ellipse coordinates.
No angle branch is used in the circle phase, and no compact Stokes
theorem is invoked. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

def cf31COneTwoGroundPhaseRational31 (u v : ℝ) : ℝ × ℝ :=
  ((u*u-v*v)/(u*u+v*v), (2*u*v)/(u*u+v*v))

theorem cf31COneTwoGroundPhaseRational_read31 (u v : ℝ) (h : 0 < u*u+v*v) :
    cf31COneTwoHarmonicGround31 u v = cf31COneTwoGroundPhaseRational31 u v := by
  let d := u*u+v*v
  let s := Real.sqrt d
  have hs : s ≠ 0 := (Real.sqrt_pos.mpr h).ne'
  have e : s*s = d := by simpa only [pow_two] using Real.sq_sqrt h.le
  have er : radius ((u,-v) : ℝ × ℝ) = d := by
    change u*u+(-v)*(-v) = d
    rw [neg_mul_neg]
  unfold cf31COneTwoHarmonicGround31 cf31UnitPhase
  rw [er]
  apply Prod.ext
  · change (u/s)*(u/s) - (v/s)*(-((-v)/s)) = (u*u-v*v)/d
    rw [← e]
    field_simp [hs]
  · change (v/s)*(u/s) + (u/s)*(-((-v)/s)) = (2*u*v)/d
    rw [← e]
    field_simp [hs]
    ring

theorem cf31COneTwoGroundPhaseRational_contDiff31 {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (U V : E → ℝ) (x : E)
    (hu : ContDiffAt ℝ ⊤ U x) (hv : ContDiffAt ℝ ⊤ V x)
    (h : 0 < U x*U x+V x*V x) :
    ContDiffAt ℝ ⊤ (fun z => cf31COneTwoGroundPhaseRational31 (U z) (V z)) x := by
  have hUU := hu.mul hu
  have hVV := hv.mul hv
  have hS := hUU.add hVV
  have hN₁ := hUU.sub hVV
  have hTwo : ContDiffAt ℝ ⊤ (fun _ : E => (2:ℝ)) x := contDiff_const.contDiffAt
  have hN₂ := (hTwo.mul hu).mul hv
  exact (hN₁.div hS h.ne').prodMk (hN₂.div hS h.ne')

theorem cf31COneTwoGroundPhaseRational_horizontal31 (u : ℝ) (h : u ≠ 0) :
    cf31COneTwoGroundPhaseRational31 u 0 = (1,0) := by
  apply Prod.ext
  · change (u*u-0*0)/(u*u+0*0) = 1
    simp only [mul_zero,sub_zero,add_zero]
    exact div_self (mul_ne_zero h h)
  · change 2*u*0/(u*u+0*0) = 0
    simp only [mul_zero,zero_div]

def cf31COneTwoSelectedAnglePhase31 (z : ℝ × ℝ) : ℝ × ℝ :=
  cf31COneTwoGroundPhaseRational31 (cf31COneTwoCollarEllipseU31 z.2)
    (cf31COneTwoCollarEllipseV31 z.2)

theorem cf31COneTwoSelectedAnglePhase_contDiffAt31 (z : ℝ × ℝ) :
    ContDiffAt ℝ ⊤ cf31COneTwoSelectedAnglePhase31 z := by
  have hU : ContDiff ℝ ⊤ (fun q : ℝ × ℝ => cf31COneTwoCollarEllipseU31 q.2) :=
    contDiff_const.mul (Real.contDiff_cos.comp contDiff_snd)
  have hV : ContDiff ℝ ⊤ (fun q : ℝ × ℝ => cf31COneTwoCollarEllipseV31 q.2) :=
    contDiff_const.mul (Real.contDiff_sin.comp contDiff_snd)
  have hm := cf31COneTwoCollarEllipseMoment31 z.2
  have h : 0 < cf31COneTwoCollarEllipseU31 z.2*cf31COneTwoCollarEllipseU31 z.2+
      cf31COneTwoCollarEllipseV31 z.2*cf31COneTwoCollarEllipseV31 z.2 := by
    nlinarith only [hm,sq_nonneg (cf31COneTwoCollarEllipseU31 z.2),
      sq_nonneg (cf31COneTwoCollarEllipseV31 z.2)]
  exact cf31COneTwoGroundPhaseRational_contDiff31 _ _ z hU.contDiffAt hV.contDiffAt h

theorem cf31COneTwoSelectedAnglePhase_nativeRead31 (G : Graph 0 2) (e : Slot 0 2) (j : Fin 2)
    (he : G.dst e = .inr j) (p : cf31COneTwoAngleChartTarget31 j) :
    cf31ARRTWEdgePhase31 G e ((cf31COneTwoOriginalAngleChart31 j).symm p).val.val =
      cf31COneTwoSelectedAnglePhase31 p.val := by
  let w := ((cf31COneTwoOriginalAngleChart31 j).symm p).val
  let u := cf31COneTwoCollarEllipseU31 p.val.2
  let v := cf31COneTwoCollarEllipseV31 p.val.2
  have h := cf31COneTwoOriginalAngleChart_ambientRead31 j p
  have hUV : cf31COneTwoTripleDirection31 j w.val = (u,v) :=
    congrArg (fun q : CF31COneTwoCollarScalar31 => q.2.2.2.1) h
  have hPhase := cf31COneTwoTripleGroundEdge_read31 G e j he w
  change cf31ARRTWEdgePhase31 G e w.val =
    cf31COneTwoHarmonicGround31 (cf31COneTwoTripleDirection31 j w.val).1
      (cf31COneTwoTripleDirection31 j w.val).2 at hPhase
  rw [hUV] at hPhase
  have hm : (2/3:ℝ)*u^2+2*v^2=1 := cf31COneTwoCollarEllipseMoment31 p.val.2
  have hp : 0 < u*u+v*v := by nlinarith only [hm,sq_nonneg u,sq_nonneg v]
  exact hPhase.trans (cf31COneTwoGroundPhaseRational_read31 u v hp)

/-- At the adjacent escaping facet the angular endpoint has zero
height, while the chosen triple coordinate remains a nonzero horizontal
direction. This is the same native phase, not just its value by fiat. -/
theorem cf31COneTwoSelectedAnglePhase_adjacent31 (z : ℝ × ℝ)
    (hv : cf31COneTwoCollarEllipseV31 z.2 = 0) :
    cf31COneTwoSelectedAnglePhase31 z = (1,0) := by
  let u := cf31COneTwoCollarEllipseU31 z.2
  have hm : (2/3:ℝ)*u^2+2*(cf31COneTwoCollarEllipseV31 z.2)^2=1 :=
    cf31COneTwoCollarEllipseMoment31 z.2
  have h : u ≠ 0 := by
    intro e
    rw [e,hv] at hm
    norm_num at hm
  unfold cf31COneTwoSelectedAnglePhase31
  rw [hv]
  exact cf31COneTwoGroundPhaseRational_horizontal31 u h

#print axioms cf31COneTwoGroundPhaseRational_read31
#print axioms cf31COneTwoGroundPhaseRational_contDiff31
#print axioms cf31COneTwoSelectedAnglePhase_contDiffAt31
#print axioms cf31COneTwoSelectedAnglePhase_nativeRead31
#print axioms cf31COneTwoSelectedAnglePhase_adjacent31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
