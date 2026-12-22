import HigherReconstruction.DiagonalSection31CFOriginalPrintPhaseInteriorSmooth31
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! At a point of the same normalized open chart, the genuine Fréchet
differential of the printed phase pulls back the circle form to the
literal printed edge row. This moves from the accepted direction-line
calculation to an ambient tangent map, before any compactification. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
variable {b m : ℕ}

private theorem cf31AffineTangent_hasDerivAt (x v : Chart ℝ b m) :
    HasDerivAt (fun t : ℝ => x+t • v) v 0 := by
  have h : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa only [one_smul] using HasDerivAt.smul_const (hasDerivAt_id' (0:ℝ)) v
  exact (hasDerivAt_const_add_iff x).mpr h

theorem cf31PrintedEdgePhase_fderivCircle
    (G : Graph b m) (x : OpenChart ℝ b m) (v : Chart ℝ b m) (e : Slot b m) :
    cf31CircleForm (cf31PrintedEdgePhase G x.val e)
      (fderiv ℝ (fun y : Chart ℝ b m => cf31PrintedEdgePhase G y e) x.val v) =
    printedCFAngleForm31 x.val v (G.src e) (G.dst e) := by
  let F : Chart ℝ b m → ℝ × ℝ := fun y => cf31PrintedEdgePhase G y e
  let L := fderiv ℝ F x.val
  have hF : HasFDerivAt F L x.val :=
    ((cf31PrintedEdgePhase_contDiffAt G x e).differentiableAt le_top).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => F (x.val+t • v)) (L v) 0 := by
    have he : x.val = x.val + (0:ℝ) • v := by rw [zero_smul, add_zero]
    exact HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hF (cf31AffineTangent_hasDerivAt x.val v) he
  have e₁ : deriv (fun t : ℝ => (F (x.val+t • v)).1) 0 = (L v).1 := by
    have f := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).comp_hasDerivAt (0 : ℝ) hline
    exact f.deriv
  have e₂ : deriv (fun t : ℝ => (F (x.val+t • v)).2) 0 = (L v).2 := by
    have f := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt).comp_hasDerivAt (0 : ℝ) hline
    exact f.deriv
  have h : cf31CircleForm (F x.val)
      (deriv (fun t : ℝ => (F (x.val+t • v)).1) 0,
        deriv (fun t : ℝ => (F (x.val+t • v)).2) 0) =
      printedCFAngleForm31 x.val v (G.src e) (G.dst e) :=
    cf31PrintedEdgePhase_circlePullback G x v e
  rw [e₁, e₂] at h
  exact h

#print axioms cf31PrintedEdgePhase_fderivCircle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
end
