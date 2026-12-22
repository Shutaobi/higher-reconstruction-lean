import HigherReconstruction.DiagonalSection31CFOriginalAerialCollisionPhase31
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The actual local extension at the interior-collision circle, jointly
in the radius and the two ambient direction coordinates. Restricting the
second factor to the direction circle gives the original collar; no
assertion about the other faces or global geometry is made. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle

private def cf31CollisionReflected (p : ℝ × (ℝ × ℝ)) : ℝ × ℝ :=
  (-p.1*p.2.1, -2-p.1*p.2.2)

theorem cf31AerialCollisionPhase_contDiffAt (u : ℝ × ℝ) :
    ContDiffAt ℝ ⊤ (fun p : ℝ × (ℝ × ℝ) => cf31AerialCollisionPhase p.1 p.2) (0,u) := by
  let X := ℝ × (ℝ × ℝ)
  let x : X := (0,u)
  have h₁ : ContDiff ℝ ⊤ (fun p : X => p.2.1) := contDiff_fst.comp contDiff_snd
  have h₂ : ContDiff ℝ ⊤ (fun p : X => p.2.2) := contDiff_snd.comp contDiff_snd
  have a : ContDiff ℝ ⊤ (fun p : X => (cf31CollisionReflected p).1) :=
    contDiff_fst.neg.mul h₁
  have b : ContDiff ℝ ⊤ (fun p : X => (cf31CollisionReflected p).2) :=
    contDiff_const.sub (contDiff_fst.mul h₂)
  have rad : ContDiff ℝ ⊤ (fun p : X => radius (cf31CollisionReflected p)) :=
    (a.mul a).add (b.mul b)
  have eq : cf31CollisionReflected x = (0,-2) := by
    apply Prod.ext
    · change -(0:ℝ)*u.1 = 0
      rw [neg_zero,zero_mul]
    · change (-2:ℝ)-0*u.2 = -2
      rw [zero_mul,sub_zero]
  have hr : 0 < radius (cf31CollisionReflected x) := by
    rw [eq]
    change (0:ℝ) < 0*0+(-2)*(-2)
    norm_num
  have d : ContDiffAt ℝ ⊤ (fun p : X => Real.sqrt (radius (cf31CollisionReflected p))) x :=
    rad.contDiffAt.sqrt hr.ne'
  have hd : Real.sqrt (radius (cf31CollisionReflected x)) ≠ 0 :=
    (Real.sqrt_pos.2 hr).ne'
  have f : ContDiffAt ℝ ⊤ (fun p : X => (cf31UnitPhase (cf31CollisionReflected p)).1) x :=
    a.contDiffAt.div d hd
  have g : ContDiffAt ℝ ⊤ (fun p : X => - (cf31UnitPhase (cf31CollisionReflected p)).2) x :=
    (b.contDiffAt.div d hd).neg
  have hs : ContDiffAt ℝ ⊤
      (fun p : X => cf31PhaseMul (-p.2) (bar (cf31UnitPhase (cf31CollisionReflected p)))) x :=
    ((h₁.neg.contDiffAt.mul f).sub (h₂.neg.contDiffAt.mul g)).prodMk
      ((h₂.neg.contDiffAt.mul f).add (h₁.neg.contDiffAt.mul g))
  have he : (fun p : X => cf31AerialCollisionPhase p.1 p.2) =
      (fun p : X => cf31PhaseMul (-p.2) (bar (cf31UnitPhase (cf31CollisionReflected p)))) := by
    funext p
    have e : bar ((0:ℝ),1) - cf31AerialCollisionPoint p.1 p.2 = cf31CollisionReflected p := by
      apply Prod.ext
      · change 0-p.1*p.2.1 = -p.1*p.2.1
        ring
      · change -1-(1+p.1*p.2.2) = -2-p.1*p.2.2
        ring
    rw [cf31AerialCollisionPhase,e]
  rw [he]
  exact hs

#print axioms cf31AerialCollisionPhase_contDiffAt
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
end
