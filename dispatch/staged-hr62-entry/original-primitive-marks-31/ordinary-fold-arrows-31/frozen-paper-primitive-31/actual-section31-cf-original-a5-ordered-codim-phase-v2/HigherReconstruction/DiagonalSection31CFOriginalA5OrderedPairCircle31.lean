import HigherReconstruction.DiagonalSection31CFOriginalA5OrderedArcPhase31
import HigherReconstruction.HRMarkedCFPrintedAngleRows31
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! One actual ordered source--target pair, before any graph enumeration.
Reuse the validated normalizing-circle calculus; the only new read is
the affine tangent line for a bare pair instead of a top-graph slot. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open Star.FaceCensus

open private cf31PhaseLine cf31UnitPhaseVelocity cf31UnitPhaseLine_hasDerivAt
  cf31CircleForm_onNormalizedVelocity cf31CircleForm_phaseMul cf31CircleForm_bar cf31Radius_bar
  from HigherReconstruction.DiagonalSection31CFPrintedEdgeCirclePullback31

private theorem cf31PrintedOrderedPairPhaseValue31 {b n : ℕ}
    (x : OpenChart ℝ b n) (v : Chart ℝ b n) (i : Fin (b+1)) (j : Vertex b n) (t : ℝ) :
    let a := aerial x.val i - point x.val j
    let b₀ := bar (aerial x.val i) - point x.val j
    let u := speed v i - tangent v j
    let w := bar (speed v i) - tangent v j
    let y := x.val + t • v
    (aerial y i - point y j : ℝ × ℝ) = cf31PhaseLine a u t ∧
      (bar (aerial y i) - point y j : ℝ × ℝ) = cf31PhaseLine b₀ w t := by
  have line (i' : Fin (b+1)) :
      aerial (x.val + t • v) i' =
        cf31PhaseLine (aerial x.val i') (speed v i') t := by
    cases i' using Fin.cases with
    | zero =>
      change ((0 : ℝ), (1 : ℝ)) = (0+t*0,1+t*0)
      simp only [mul_zero, add_zero]
    | succ i => rfl
  have qline (j' : Vertex b n) :
      point (x.val + t • v) j' = cf31PhaseLine (point x.val j') (tangent v j') t := by
    cases j' with
    | inl i => exact line i
    | inr j =>
      change ((x.val (.inr j) + t*v (.inr j)), (0 : ℝ)) =
        ((x.val (.inr j) + t*v (.inr j)), 0+t*0)
      rw [mul_zero, add_zero]
  dsimp only
  rw [line, qline]
  constructor
  · apply Prod.ext
    · change (aerial x.val i).1 + t * (speed v i).1 -
          ((point x.val j).1 + t * (tangent v j).1) =
        ((aerial x.val i).1 - (point x.val j).1) +
          t * ((speed v i).1 - (tangent v j).1)
      ring
    · change (aerial x.val i).2 + t * (speed v i).2 -
          ((point x.val j).2 + t * (tangent v j).2) =
        ((aerial x.val i).2 - (point x.val j).2) +
          t * ((speed v i).2 - (tangent v j).2)
      ring
  · apply Prod.ext
    · change (aerial x.val i).1 + t * (speed v i).1 -
          ((point x.val j).1 + t * (tangent v j).1) =
        ((aerial x.val i).1 - (point x.val j).1) +
          t * ((speed v i).1 - (tangent v j).1)
      ring
    · change -((aerial x.val i).2 + t * (speed v i).2) -
          ((point x.val j).2 + t * (tangent v j).2) =
        (-(aerial x.val i).2 - (point x.val j).2) +
          t * (-(speed v i).2 - (tangent v j).2)
      ring

theorem cf31PrintedOrderedPairPhase_circlePullback31 {b n : ℕ}
    (x : OpenChart ℝ b n) (v : Chart ℝ b n) (i : Fin (b+1)) (j : Vertex b n)
    (h : j ≠ .inl i) :
    cf31CircleForm (cf31PrintedOrderedPairPhase31 x.val i j)
      (deriv (fun t : ℝ => (cf31PrintedOrderedPairPhase31 (x.val+t • v) i j).1) 0,
       deriv (fun t : ℝ => (cf31PrintedOrderedPairPhase31 (x.val+t • v) i j).2) 0) =
      printedCFAngleForm31 x.val v i j := by
  let a := aerial x.val i - point x.val j
  let b₀ := bar (aerial x.val i) - point x.val j
  let u := speed v i - tangent v j
  let w := bar (speed v i) - tangent v j
  obtain ⟨ha, hb⟩ : 0 < radius a ∧ 0 < radius b₀ := cf31PrintedOrderedPair_radii31 x i j h
  let A (t : ℝ) := cf31UnitPhase (cf31PhaseLine a u t)
  let B (t : ℝ) := cf31UnitPhase (cf31PhaseLine b₀ w t)
  let da := cf31UnitPhaseVelocity a u
  let db := cf31UnitPhaseVelocity b₀ w
  have p : ∀ t : ℝ, cf31PrintedOrderedPairPhase31 (x.val+t • v) i j = cf31PhaseMul (A t) (bar (B t)) := by
    intro t
    obtain ⟨h1,h2⟩ := cf31PrintedOrderedPairPhaseValue31 x v i j t
    change aerial (x.val+t • v) i - point (x.val+t • v) j =
      cf31PhaseLine a u t at h1
    change bar (aerial (x.val+t • v) i) - point (x.val+t • v) j =
      cf31PhaseLine b₀ w t at h2
    unfold cf31PrintedOrderedPairPhase31 cf31HarmonicPairPhase
    rw [h1,h2]
  have e1 : (fun t : ℝ => (cf31PrintedOrderedPairPhase31 (x.val+t • v) i j).1) =
      (fun t : ℝ => (cf31PhaseMul (A t) (bar (B t))).1) :=
    funext fun t => congrArg Prod.fst (p t)
  have e2 : (fun t : ℝ => (cf31PrintedOrderedPairPhase31 (x.val+t • v) i j).2) =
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

theorem cf31PrintedCodimArcPhase_circlePullback31 {b n : ℕ} {G : Codim b n}
    (x : OpenChart ℝ b n) (v : Chart ℝ b n) (e : ↥G.arcs) :
    cf31CircleForm (cf31PrintedCodimArcPhase31 x.val e)
      (deriv (fun t : ℝ => (cf31PrintedCodimArcPhase31 (x.val+t • v) e).1) 0,
       deriv (fun t : ℝ => (cf31PrintedCodimArcPhase31 (x.val+t • v) e).2) 0) /
        (2 * Real.pi) =
      printedCFAngleForm31 x.val v e.val.1 e.val.2 / (2 * Real.pi) :=
  congrArg (fun z : ℝ => z / (2 * Real.pi))
    (cf31PrintedOrderedPairPhase_circlePullback31 x v _ _ (G.proper e.val e.property))

#print axioms cf31PrintedOrderedPairPhase_circlePullback31
#print axioms cf31PrintedCodimArcPhase_circlePullback31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
end
