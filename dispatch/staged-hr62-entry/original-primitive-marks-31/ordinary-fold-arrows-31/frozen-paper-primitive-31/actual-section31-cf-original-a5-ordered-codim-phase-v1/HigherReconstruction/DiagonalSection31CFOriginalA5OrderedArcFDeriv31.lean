import HigherReconstruction.DiagonalSection31CFOriginalA5OrderedPairCircle31
import HigherReconstruction.DiagonalSection31CFOriginalPrintPhaseInteriorSmooth31
import Mathlib.Analysis.Calculus.Deriv.Comp
import Batteries.Tactic.OpenPrivate

/-! Actual Fréchet pullback on the same Codim arc. The first derivative
is read before and independently of compact boundary applicability. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open Star.FaceCensus

open private cf31Aerial_contDiff cf31Point_contDiff cf31Bar_contDiff cf31UnitPhase_contDiffAt
  cf31PhaseMul_contDiff from HigherReconstruction.DiagonalSection31CFOriginalPrintPhaseInteriorSmooth31

private theorem cf31PrintedOrderedPairPhase_contDiffAt31 {b n : ℕ} (x : OpenChart ℝ b n)
    (i : Fin (b+1)) (j : Vertex b n) (h : j ≠ .inl i) :
    ContDiffAt ℝ ⊤ (fun y : Chart ℝ b n => cf31PrintedOrderedPairPhase31 y i j) x.val := by
  obtain ⟨ha, hb⟩ := cf31PrintedOrderedPair_radii31 x i j h
  have da : ContDiff ℝ ⊤ (fun y : Chart ℝ b n => aerial y i - point y j) :=
    (cf31Aerial_contDiff i).sub (cf31Point_contDiff j)
  have db : ContDiff ℝ ⊤ (fun y : Chart ℝ b n => bar (aerial y i) - point y j) :=
    (cf31Bar_contDiff.comp (cf31Aerial_contDiff i)).sub (cf31Point_contDiff j)
  have A := (cf31UnitPhase_contDiffAt _ ha).comp x.val da.contDiffAt
  have B := (cf31UnitPhase_contDiffAt _ hb).comp x.val db.contDiffAt
  exact cf31PhaseMul_contDiff A (cf31Bar_contDiff.contDiffAt.comp x.val B)

theorem cf31PrintedCodimArcPhase_fderivCircle31 {b n : ℕ} {G : Codim b n}
    (x : OpenChart ℝ b n) (v : Chart ℝ b n) (e : ↥G.arcs) :
    cf31CircleForm (cf31PrintedCodimArcPhase31 x.val e)
      (fderiv ℝ (fun y => cf31PrintedCodimArcPhase31 y e) x.val v) / (2 * Real.pi) =
      printedCFAngleForm31 x.val v e.val.1 e.val.2 / (2 * Real.pi) := by
  let F : Chart ℝ b n → ℝ × ℝ := fun y => cf31PrintedCodimArcPhase31 y e
  let L := fderiv ℝ F x.val
  have hF : HasFDerivAt F L x.val :=
    ((cf31PrintedOrderedPairPhase_contDiffAt31 x _ _
      (G.proper e.val e.property)).differentiableAt le_top).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => x.val+t • v) v 0 :=
    (hasDerivAt_const_add_iff x.val).mpr (by
      simpa only [one_smul] using HasDerivAt.smul_const (hasDerivAt_id' (0:ℝ)) v)
  have he : x.val = x.val + (0:ℝ) • v := by rw [zero_smul, add_zero]
  have hFline : HasDerivAt (fun t : ℝ => F (x.val+t • v)) (L v) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) hF hline he
  have e₁ : deriv (fun t : ℝ => (F (x.val+t • v)).1) 0 = (L v).1 :=
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).comp_hasDerivAt (0:ℝ) hFline).deriv
  have e₂ : deriv (fun t : ℝ => (F (x.val+t • v)).2) 0 = (L v).2 :=
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt).comp_hasDerivAt (0:ℝ) hFline).deriv
  have hr : cf31CircleForm (F x.val)
      (deriv (fun t : ℝ => (F (x.val+t • v)).1) 0,
       deriv (fun t : ℝ => (F (x.val+t • v)).2) 0) / (2*Real.pi) =
      printedCFAngleForm31 x.val v e.val.1 e.val.2 / (2*Real.pi) :=
    cf31PrintedCodimArcPhase_circlePullback31 x v e
  rw [e₁, e₂] at hr
  exact hr

#print axioms cf31PrintedCodimArcPhase_fderivCircle31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
end
