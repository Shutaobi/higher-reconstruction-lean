import HigherReconstruction.DiagonalSection31CFPrintedEdgeCirclePullback31
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The interior phase itself is smooth at every point of the literal
printed open chart. The coordinate proof uses the same rational
normalization and the two already verified positive radii, and makes
no assertion about extending the chart or its denominators to a face. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
variable {b m : ℕ}

private theorem cf31Aerial_contDiff (i : Fin (b+1)) :
    ContDiff ℝ ⊤ (fun x : Chart ℝ b m => aerial x i) := by
  cases i using Fin.cases with
  | zero => exact contDiff_const
  | succ j =>
    exact (contDiff_apply ℝ ℝ (.inl (j,false) : Slot b m)).prodMk
      (contDiff_apply ℝ ℝ (.inl (j,true) : Slot b m))

private theorem cf31Point_contDiff (j : Vertex b m) :
    ContDiff ℝ ⊤ (fun x : Chart ℝ b m => point x j) := by
  cases j with
  | inl i => exact cf31Aerial_contDiff i
  | inr k => exact (contDiff_apply ℝ ℝ (.inr k : Slot b m)).prodMk contDiff_const

private theorem cf31Bar_contDiff :
    ContDiff ℝ ⊤ (bar : ℝ × ℝ → ℝ × ℝ) :=
  contDiff_fst.prodMk contDiff_snd.neg

private theorem cf31Radius_contDiff :
    ContDiff ℝ ⊤ (radius : ℝ × ℝ → ℝ) :=
  (contDiff_fst.mul contDiff_fst).add (contDiff_snd.mul contDiff_snd)

private theorem cf31UnitPhase_contDiffAt (z : ℝ × ℝ) (hz : 0 < radius z) :
    ContDiffAt ℝ ⊤ cf31UnitPhase z := by
  have h : ContDiffAt ℝ ⊤ (fun p : ℝ × ℝ => Real.sqrt (radius p)) z :=
    cf31Radius_contDiff.contDiffAt.sqrt (ne_of_gt hz)
  have hz₀ : Real.sqrt (radius z) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hz)
  exact (ContDiffAt.div contDiff_fst.contDiffAt h hz₀).prodMk
    (ContDiffAt.div contDiff_snd.contDiffAt h hz₀)

private theorem cf31PhaseMul_contDiff {x : Chart ℝ b m} {A B : Chart ℝ b m → ℝ × ℝ}
    (hA : ContDiffAt ℝ ⊤ A x) (hB : ContDiffAt ℝ ⊤ B x) :
    ContDiffAt ℝ ⊤ (fun y => cf31PhaseMul (A y) (B y)) x := by
  have A₁ : ContDiffAt ℝ ⊤ (fun y => (A y).1) x := contDiff_fst.contDiffAt.comp x hA
  have A₂ : ContDiffAt ℝ ⊤ (fun y => (A y).2) x := contDiff_snd.contDiffAt.comp x hA
  have B₁ : ContDiffAt ℝ ⊤ (fun y => (B y).1) x := contDiff_fst.contDiffAt.comp x hB
  have B₂ : ContDiffAt ℝ ⊤ (fun y => (B y).2) x := contDiff_snd.contDiffAt.comp x hB
  exact ((A₁.mul B₁).sub (A₂.mul B₂)).prodMk ((A₂.mul B₁).add (A₁.mul B₂))

theorem cf31PrintedEdgePhase_contDiffAt (G : Graph b m) (x : OpenChart ℝ b m) (e : Slot b m) :
    ContDiffAt ℝ ⊤ (fun y : Chart ℝ b m => cf31PrintedEdgePhase G y e) x.val := by
  have da : ContDiff ℝ ⊤ (fun y : Chart ℝ b m => aerial y (G.src e) - point y (G.dst e)) :=
    (cf31Aerial_contDiff (G.src e)).sub (cf31Point_contDiff (G.dst e))
  have db : ContDiff ℝ ⊤ (fun y : Chart ℝ b m => bar (aerial y (G.src e)) - point y (G.dst e)) :=
    (cf31Bar_contDiff.comp (cf31Aerial_contDiff (G.src e))).sub (cf31Point_contDiff (G.dst e))
  have ha := (cf31UnitPhase_contDiffAt _ (printedCF_directRadius_pos31 G x e)).comp x.val da.contDiffAt
  have hb := (cf31UnitPhase_contDiffAt _ (printedCF_reflectedRadius_pos31 G x e)).comp x.val db.contDiffAt
  exact cf31PhaseMul_contDiff ha (cf31Bar_contDiff.contDiffAt.comp x.val hb)

#print axioms cf31PrintedEdgePhase_contDiffAt
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
end
