import HigherReconstruction.DiagonalSection31CFOriginalA5S2InternalGroundGapResidual31
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Ring

/-! The moving aerial and an actual retained ground label in the
original S₂ collar with one internal real label. The outer aerial
anchor is unchanged. The block of the true derivative in column
order (inward scale, inner ground slot, outer center) has determinant
r > 0 on the strict side. This is the local m'=1 convention of AMM
I.2.2(1), whose geometric outward sign is -1 independent of the
number of real labels preceding the block. This is a local frame
calculation, not a global Stokes or face-coverage assertion. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.StarCluster.Index

variable {b m l : ℕ}

def cf31OriginalA5MixedSingleGroundBlock31 (r u : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 1; 1, 0, 0; u, r, 1]

theorem cf31OriginalA5MixedSingleGroundBlock_det31 (r u : ℝ) :
    (cf31OriginalA5MixedSingleGroundBlock31 r u).det = r := by
  unfold cf31OriginalA5MixedSingleGroundBlock31
  rw [Matrix.det_fin_three]
  change (0:ℝ)*0*1 - 0*0*r - 0*1*1 + 0*0*u + 1*1*r - 1*0*u = r
  ring

/-- This equality reads exactly the three component functions from
the actual native collar. In particular the third coordinate is
the retained inner ground label, not the collapsed outer center. -/
theorem cf31OriginalA5MixedSingleGround_read31 (C : Index m 1 l) (x : Chart ℝ b (l+1))
    (r u q : ℝ) :
    let X := C.chart r (fun _ : Fin 1 => u) (Function.update x (.inr C.mark) q)
    ((aerial X moving).1, (aerial X moving).2, X (.inr (C.split.symm (.inl 0)))) =
      (q,r,q+r*u) := by
  intro X
  have ha := C.moving_point r (fun _ : Fin 1 => u) (Function.update x (.inr C.mark) q)
  have hr : aerial X moving = (q,r) := by
    simpa only [X,Function.update_self] using ha
  have hg : X (.inr (C.split.symm (.inl 0))) = q+r*u := by
    change (C.chart r (fun _ : Fin 1 => u) (Function.update x (.inr C.mark) q))
      (.inr (C.split.symm (.inl 0))) = q+r*u
    simp only [chart,Equiv.apply_symm_apply,Sum.elim_inl,Function.update_self]
  rw [hr,hg]

/-- Ambient derivative in the exact frame used to determine the sign;
the continuous formula at radius zero is included, but invertibility
there is not claimed for the blow-down. -/
theorem cf31OriginalA5MixedSingleGround_derivative31
    (C : Index m 1 l) (x : Chart ℝ b (l+1)) (r u q : ℝ) :
    let F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p =>
      let X := C.chart p.1 (fun _ : Fin 1 => p.2.1)
        (Function.update x (.inr C.mark) p.2.2)
      ((aerial X moving).1,(aerial X moving).2,X (.inr (C.split.symm (.inl 0))))
    ∀ h : ℝ × ℝ × ℝ, fderiv ℝ F (r,u,q) h =
      (h.2.2,h.1,h.2.2 + (r * h.2.1 + u * h.1)) := by
  intro F h
  let P : ℝ × ℝ × ℝ := (r,u,q)
  let dρ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let du := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let dq := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hρ : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.1) dρ P := hasFDerivAt_fst
  have hd : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.2)
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) P := hasFDerivAt_snd
  have hu : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.2.1) du P :=
    hd.fst
  have hq : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.2.2) dq P :=
    hd.snd
  have e : F = fun p : ℝ × ℝ × ℝ => (p.2.2,p.1,p.2.2+p.1*p.2.1) := by
    funext p
    exact cf31OriginalA5MixedSingleGround_read31 C x p.1 p.2.1 p.2.2
  have H := (hq.prodMk (hρ.prodMk (hq.add (hρ.fun_mul hu)))).fderiv
  exact congrArg (fun L : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) => L h)
    ((congrArg (fun f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ => fderiv ℝ f P) e).trans H)

theorem cf31OriginalA5MixedSingleGround_outward31 (r u : ℝ) (hr : 0 < r) (ℓ : ℕ) :
    -(cf31OriginalA5MixedSingleGroundBlock31 r u).det / r =
      (-1 : ℝ) ^ (ℓ * 1 + ℓ + 1) := by
  rw [cf31OriginalA5MixedSingleGroundBlock_det31,neg_div,div_self hr.ne']
  rw [show ℓ * 1 + ℓ + 1 = 2 * ℓ + 1 by omega,pow_succ,pow_mul]
  norm_num

#print axioms cf31OriginalA5MixedSingleGroundBlock_det31
#print axioms cf31OriginalA5MixedSingleGround_read31
#print axioms cf31OriginalA5MixedSingleGround_derivative31
#print axioms cf31OriginalA5MixedSingleGround_outward31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.StarCluster.Index
end
