import HigherReconstruction.DiagonalBRTVOriginalCFOpenChartDenominators31
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The normalized S¹ phase of the actual printed edge, in real pair
coordinates, on the literal interior affine tangent line. There is no
choice of argument and no compactified form or integrability assumption. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle

def cf31UnitPhase (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 / Real.sqrt (radius z), z.2 / Real.sqrt (radius z))

def cf31PhaseMul (z w : ℝ × ℝ) : ℝ × ℝ :=
  (z.1*w.1 - z.2*w.2, z.2*w.1 + z.1*w.2)

/-- The circle one-form Im(conj z * dz) in the same two coordinates. -/
def cf31CircleForm (z v : ℝ × ℝ) : ℝ := z.1*v.2 - z.2*v.1

theorem cf31UnitPhase_radius (z : ℝ × ℝ) (h : 0 < radius z) :
    radius (cf31UnitPhase z) = 1 := by
  have s : Real.sqrt (radius z) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 h)
  have sq : Real.sqrt (radius z) ^ 2 = radius z := Real.sq_sqrt h.le
  have e : ((z.1 / Real.sqrt (radius z)) * (z.1 / Real.sqrt (radius z)) +
      (z.2 / Real.sqrt (radius z)) * (z.2 / Real.sqrt (radius z))) =
      (z.1*z.1 + z.2*z.2) / (Real.sqrt (radius z) ^ 2) := by
    field_simp [s]
  change ((z.1 / Real.sqrt (radius z)) * (z.1 / Real.sqrt (radius z)) +
    (z.2 / Real.sqrt (radius z)) * (z.2 / Real.sqrt (radius z))) = 1
  rw [e, sq]
  change radius z / radius z = 1
  exact div_self (ne_of_gt h)

private def cf31PhaseLine (z v : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  (z.1 + t*v.1, z.2 + t*v.2)

private def cf31PhaseNormSlope (z v : ℝ × ℝ) : ℝ :=
  (1 / (2 * Real.sqrt (radius z))) *
    (v.1*z.1 + z.1*v.1 + (v.2*z.2 + z.2*v.2))

private def cf31UnitPhaseVelocity (z v : ℝ × ℝ) : ℝ × ℝ :=
  ((v.1*Real.sqrt (radius z) - z.1*cf31PhaseNormSlope z v) / (Real.sqrt (radius z) ^ 2),
   (v.2*Real.sqrt (radius z) - z.2*cf31PhaseNormSlope z v) / (Real.sqrt (radius z) ^ 2))

private theorem cf31UnitPhaseLine_hasDerivAt (z v : ℝ × ℝ) (h : 0 < radius z) :
    HasDerivAt (fun t : ℝ => (cf31UnitPhase (cf31PhaseLine z v t)).1)
        (cf31UnitPhaseVelocity z v).1 0 ∧
    HasDerivAt (fun t : ℝ => (cf31UnitPhase (cf31PhaseLine z v t)).2)
        (cf31UnitPhaseVelocity z v).2 0 := by
  have coord (c d : ℝ) : HasDerivAt (fun t : ℝ => c + t*d) d 0 := by
    have hmul : HasDerivAt (fun t : ℝ => t*d) d 0 := by
      simpa only [one_mul] using HasDerivAt.mul_const (hasDerivAt_id' (0 : ℝ)) d
    exact (hasDerivAt_const_add_iff c).mpr hmul
  have ha := coord z.1 v.1
  have hb := coord z.2 v.2
  have hr : HasDerivAt (fun t : ℝ => radius (cf31PhaseLine z v t))
      (v.1*z.1 + z.1*v.1 + (v.2*z.2 + z.2*v.2)) 0 := by
    simpa only [radius, cf31PhaseLine, zero_mul, add_zero] using
      HasDerivAt.fun_add (HasDerivAt.fun_mul ha ha) (HasDerivAt.fun_mul hb hb)
  have hz : radius (cf31PhaseLine z v 0) = radius z := by
    simp only [cf31PhaseLine, zero_mul, add_zero]
  have ht : radius (cf31PhaseLine z v 0) ≠ 0 := by
    rw [hz]
    exact ne_of_gt h
  have hs : HasDerivAt (fun t : ℝ => Real.sqrt (radius (cf31PhaseLine z v t)))
      (cf31PhaseNormSlope z v) 0 := by
    simpa only [Function.comp_def, cf31PhaseNormSlope, hz]
      using (Real.hasDerivAt_sqrt ht).comp (0 : ℝ) hr
  have hv : Real.sqrt (radius (cf31PhaseLine z v 0)) ≠ 0 := by
    rw [hz]
    exact ne_of_gt (Real.sqrt_pos.2 h)
  refine ⟨?_,?_⟩
  · simpa only [cf31UnitPhase, cf31UnitPhaseVelocity, cf31PhaseLine, hz, zero_mul, add_zero]
      using ha.div hs hv
  · simpa only [cf31UnitPhase, cf31UnitPhaseVelocity, cf31PhaseLine, hz, zero_mul, add_zero]
      using hb.div hs hv

private theorem cf31CircleForm_onNormalizedVelocity (z v : ℝ × ℝ) (h : 0 < radius z) :
    cf31CircleForm (cf31UnitPhase z) (cf31UnitPhaseVelocity z v) = dArg z v := by
  let r := Real.sqrt (radius z)
  let s := cf31PhaseNormSlope z v
  have hne : r ≠ 0 := ne_of_gt (Real.sqrt_pos.2 h)
  have ha : radius z = r ^ 2 := (Real.sq_sqrt h.le).symm
  change (z.1/r)*((v.2*r-z.2*s)/r^2) -
    (z.2/r)*((v.1*r-z.1*s)/r^2) = (z.1*v.2-z.2*v.1)/radius z
  rw [ha]
  field_simp [hne]
  ring

private theorem cf31CircleForm_phaseMul (z w vz vw : ℝ × ℝ) :
    cf31CircleForm (cf31PhaseMul z w)
      (cf31PhaseMul vz w + cf31PhaseMul z vw) =
    radius w * cf31CircleForm z vz + radius z * cf31CircleForm w vw := by
  change (z.1*w.1-z.2*w.2) * ((vz.2*w.1+vz.1*w.2) + (z.2*vw.1+z.1*vw.2)) -
    (z.2*w.1+z.1*w.2) * ((vz.1*w.1-vz.2*w.2) + (z.1*vw.1-z.2*vw.2)) =
    (w.1*w.1+w.2*w.2)*(z.1*vz.2-z.2*vz.1) +
    (z.1*z.1+z.2*z.2)*(w.1*vw.2-w.2*vw.1)
  ring

private theorem cf31CircleForm_bar (z v : ℝ × ℝ) :
    cf31CircleForm (bar z) (bar v) = - cf31CircleForm z v := by
  change z.1 * (-v.2) - (-z.2) * v.1 = -(z.1*v.2-z.2*v.1)
  ring

private theorem cf31Radius_bar (z : ℝ × ℝ) : radius (bar z) = radius z := by
  change z.1*z.1 + (-z.2)*(-z.2) = z.1*z.1 + z.2*z.2
  rw [neg_mul_neg]

private theorem cf31PrintedPhaseValue {b n : ℕ} (G : Graph b n)
    (x : OpenChart ℝ b n) (v : Chart ℝ b n) (e : Slot b n) (t : ℝ) :
    let a := aerial x.val (G.src e) - point x.val (G.dst e)
    let b₀ := bar (aerial x.val (G.src e)) - point x.val (G.dst e)
    let u := speed v (G.src e) - tangent v (G.dst e)
    let w := bar (speed v (G.src e)) - tangent v (G.dst e)
    let y := x.val + t • v
    (aerial y (G.src e) - point y (G.dst e) : ℝ × ℝ) = cf31PhaseLine a u t ∧
      (bar (aerial y (G.src e)) - point y (G.dst e) : ℝ × ℝ) = cf31PhaseLine b₀ w t := by
  have line (i : Fin (b+1)) :
      aerial (x.val + t • v) i =
        cf31PhaseLine (aerial x.val i) (speed v i) t := by
    cases i using Fin.cases with
    | zero =>
      change ((0 : ℝ), (1 : ℝ)) = (0+t*0,1+t*0)
      simp only [mul_zero, add_zero]
    | succ i => rfl
  have qline (j : Vertex b n) :
      point (x.val + t • v) j = cf31PhaseLine (point x.val j) (tangent v j) t := by
    cases j with
    | inl i => exact line i
    | inr j =>
      change ((x.val (.inr j) + t*v (.inr j)), (0 : ℝ)) =
        ((x.val (.inr j) + t*v (.inr j)), 0+t*0)
      rw [mul_zero, add_zero]
  dsimp only
  rw [line, qline]
  constructor
  · apply Prod.ext
    · change (aerial x.val (G.src e)).1 + t * (speed v (G.src e)).1 -
          ((point x.val (G.dst e)).1 + t * (tangent v (G.dst e)).1) =
        ((aerial x.val (G.src e)).1 - (point x.val (G.dst e)).1) +
          t * ((speed v (G.src e)).1 - (tangent v (G.dst e)).1)
      ring
    · change (aerial x.val (G.src e)).2 + t * (speed v (G.src e)).2 -
          ((point x.val (G.dst e)).2 + t * (tangent v (G.dst e)).2) =
        ((aerial x.val (G.src e)).2 - (point x.val (G.dst e)).2) +
          t * ((speed v (G.src e)).2 - (tangent v (G.dst e)).2)
      ring
  · apply Prod.ext
    · change (aerial x.val (G.src e)).1 + t * (speed v (G.src e)).1 -
          ((point x.val (G.dst e)).1 + t * (tangent v (G.dst e)).1) =
        ((aerial x.val (G.src e)).1 - (point x.val (G.dst e)).1) +
          t * ((speed v (G.src e)).1 - (tangent v (G.dst e)).1)
      ring
    · change -((aerial x.val (G.src e)).2 + t * (speed v (G.src e)).2) -
          ((point x.val (G.dst e)).2 + t * (tangent v (G.dst e)).2) =
        (-(aerial x.val (G.src e)).2 - (point x.val (G.dst e)).2) +
          t * (-(speed v (G.src e)).2 - (tangent v (G.dst e)).2)
      ring

/-- The phase of the printed direct/reflected quotient, in the original
chart. Pair multiplication and bar are complex multiplication and
conjugation expressed without any branch of argument. -/
def cf31PrintedEdgePhase {b n : ℕ} (G : Graph b n)
    (x : Chart ℝ b n) (e : Slot b n) : ℝ × ℝ :=
  cf31PhaseMul (cf31UnitPhase (aerial x (G.src e) - point x (G.dst e)))
    (bar (cf31UnitPhase (bar (aerial x (G.src e)) - point x (G.dst e))))

theorem cf31PrintedEdgePhase_circlePullback {b n : ℕ} (G : Graph b n)
    (x : OpenChart ℝ b n) (v : Chart ℝ b n) (e : Slot b n) :
    cf31CircleForm (cf31PrintedEdgePhase G x.val e)
      (deriv (fun t : ℝ => (cf31PrintedEdgePhase G (x.val+t • v) e).1) 0,
       deriv (fun t : ℝ => (cf31PrintedEdgePhase G (x.val+t • v) e).2) 0) =
      printedCFAngleForm31 x.val v (G.src e) (G.dst e) := by
  let a := aerial x.val (G.src e) - point x.val (G.dst e)
  let b₀ := bar (aerial x.val (G.src e)) - point x.val (G.dst e)
  let u := speed v (G.src e) - tangent v (G.dst e)
  let w := bar (speed v (G.src e)) - tangent v (G.dst e)
  have ha : 0 < radius a := printedCF_directRadius_pos31 G x e
  have hb : 0 < radius b₀ := printedCF_reflectedRadius_pos31 G x e
  let A (t : ℝ) := cf31UnitPhase (cf31PhaseLine a u t)
  let B (t : ℝ) := cf31UnitPhase (cf31PhaseLine b₀ w t)
  let da := cf31UnitPhaseVelocity a u
  let db := cf31UnitPhaseVelocity b₀ w
  have p : ∀ t : ℝ, cf31PrintedEdgePhase G (x.val + t • v) e = cf31PhaseMul (A t) (bar (B t)) := by
    intro t
    obtain ⟨h1,h2⟩ := cf31PrintedPhaseValue G x v e t
    change aerial (x.val+t • v) (G.src e) - point (x.val+t • v) (G.dst e) =
      cf31PhaseLine a u t at h1
    change bar (aerial (x.val+t • v) (G.src e)) - point (x.val+t • v) (G.dst e) =
      cf31PhaseLine b₀ w t at h2
    unfold cf31PrintedEdgePhase
    rw [h1,h2]
  have e1 : (fun t : ℝ => (cf31PrintedEdgePhase G (x.val+t • v) e).1) =
      (fun t : ℝ => (cf31PhaseMul (A t) (bar (B t))).1) :=
    funext fun t => congrArg Prod.fst (p t)
  have e2 : (fun t : ℝ => (cf31PrintedEdgePhase G (x.val+t • v) e).2) =
      (fun t : ℝ => (cf31PhaseMul (A t) (bar (B t))).2) :=
    funext fun t => congrArg Prod.snd (p t)
  obtain ⟨ha1,ha2⟩ : HasDerivAt (fun t : ℝ => (A t).1) da.1 0 ∧
      HasDerivAt (fun t : ℝ => (A t).2) da.2 0 :=
    cf31UnitPhaseLine_hasDerivAt a u ha
  obtain ⟨hb1,hb2⟩ : HasDerivAt (fun t : ℝ => (B t).1) db.1 0 ∧
      HasDerivAt (fun t : ℝ => (B t).2) db.2 0 :=
    cf31UnitPhaseLine_hasDerivAt b₀ w hb
  have hb2bar : HasDerivAt (fun t : ℝ => -(B t).2) (-db.2) 0 :=
    HasDerivAt.fun_neg hb2
  have d1 : HasDerivAt (fun t : ℝ => (cf31PhaseMul (A t) (bar (B t))).1)
      ((cf31PhaseMul da (bar (B 0)) + cf31PhaseMul (A 0) (bar db)).1) 0 := by
    refine HasDerivAt.congr_deriv
      (HasDerivAt.fun_sub (HasDerivAt.fun_mul ha1 hb1) (HasDerivAt.fun_mul ha2 hb2bar)) ?_
    change (da.1 * (B 0).1 + (A 0).1 * db.1) -
        (da.2 * (-(B 0).2) + (A 0).2 * (-db.2)) =
      (da.1 * (B 0).1 - da.2 * (-(B 0).2)) +
        ((A 0).1 * db.1 - (A 0).2 * (-db.2))
    ring
  have d2 : HasDerivAt (fun t : ℝ => (cf31PhaseMul (A t) (bar (B t))).2)
      ((cf31PhaseMul da (bar (B 0)) + cf31PhaseMul (A 0) (bar db)).2) 0 := by
    refine HasDerivAt.congr_deriv
      (HasDerivAt.fun_add (HasDerivAt.fun_mul ha2 hb1) (HasDerivAt.fun_mul ha1 hb2bar)) ?_
    change (da.2 * (B 0).1 + (A 0).2 * db.1) +
        (da.1 * (-(B 0).2) + (A 0).1 * (-db.2)) =
      (da.2 * (B 0).1 + da.1 * (-(B 0).2)) +
        ((A 0).2 * db.1 + (A 0).1 * (-db.2))
    ring
  have a0 : A 0 = cf31UnitPhase a := by
    have p0 : cf31PhaseLine a u 0 = a := by
      apply Prod.ext <;> simp only [cf31PhaseLine, zero_mul, add_zero]
    exact congrArg cf31UnitPhase p0
  have b0 : B 0 = cf31UnitPhase b₀ := by
    have p0 : cf31PhaseLine b₀ w 0 = b₀ := by
      apply Prod.ext <;> simp only [cf31PhaseLine, zero_mul, add_zero]
    exact congrArg cf31UnitPhase p0
  rw [e1,e2,d1.deriv,d2.deriv,a0,b0]
  change cf31CircleForm (cf31PhaseMul (cf31UnitPhase a) (bar (cf31UnitPhase b₀)))
      (cf31PhaseMul da (bar (cf31UnitPhase b₀)) + cf31PhaseMul (cf31UnitPhase a) (bar db)) =
    dArg a u - dArg b₀ w
  rw [cf31CircleForm_phaseMul, cf31Radius_bar,
    cf31UnitPhase_radius a ha, cf31UnitPhase_radius b₀ hb,
    cf31CircleForm_bar, one_mul, one_mul, ← sub_eq_add_neg]
  change cf31CircleForm (cf31UnitPhase a) (cf31UnitPhaseVelocity a u) -
      cf31CircleForm (cf31UnitPhase b₀) (cf31UnitPhaseVelocity b₀ w) =
    dArg a u - dArg b₀ w
  rw [cf31CircleForm_onNormalizedVelocity a u ha, cf31CircleForm_onNormalizedVelocity b₀ w hb]

#print axioms cf31UnitPhase_radius
#print axioms cf31PrintedEdgePhase_circlePullback
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
end
