import HigherReconstruction.DiagonalSection31CFOriginalARRTWOpenCentredPhase31
import HigherReconstruction.DiagonalSection31CFOriginalForgetPhaseRadii31
import Batteries.Tactic.OpenPrivate

/-! Literal chain-rule form of the centered-section calculation: on the
original strict chamber the actual ambient edge phase is smooth, and
pulling back its angular differential by the actual section gives the
frozen printed one-form on each original tangent vector. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
variable {b n : ℕ}
open private cf31Bar_contDiff cf31UnitPhase_contDiffAt
  from HigherReconstruction.DiagonalSection31CFOriginalPrintPhaseInteriorSmooth31
open private cf31ARRTWAmbientAerial_raw31 cf31ARRTWAmbientVertex_raw31
  from HigherReconstruction.DiagonalSection31CFOriginalARRTWOpenCentredPhase31

private theorem cf31ARRTWAmbientAerial_contDiff31 (i : Fin (b+1)) :
    ContDiff ℝ ⊤ (fun z : CF31A8AffineFrame b n => cf31ARRTWAmbientAerial z i) := by
  cases i using Fin.cases with
  | zero => exact (contDiff_apply ℝ ℝ (.inl false : Sum Bool (Slot b n))).prodMk
      (contDiff_apply ℝ ℝ (.inl true : Sum Bool (Slot b n)))
  | succ j => exact (contDiff_apply ℝ ℝ (.inr (.inl (j,false)) : Sum Bool (Slot b n))).prodMk
      (contDiff_apply ℝ ℝ (.inr (.inl (j,true)) : Sum Bool (Slot b n)))

private theorem cf31ARRTWAmbientVertex_contDiff31 (j : Vertex b n) :
    ContDiff ℝ ⊤ (fun z : CF31A8AffineFrame b n => cf31ARRTWAmbientVertex z j) := by
  rcases j with i | j
  · exact cf31ARRTWAmbientAerial_contDiff31 i
  · exact (contDiff_apply ℝ ℝ (.inr (.inr j) : Sum Bool (Slot b n))).prodMk contDiff_const

theorem cf31ARRTWAmbientEdgePhase_contDiffAt31 (G : Graph b n) (e : Slot b n)
    (x : OpenChart ℝ b n) :
    ContDiffAt ℝ ⊤ (cf31ARRTWAmbientEdgePhase G e) (cf31ARRTWAmbientSection x.val) := by
  let U := cf31ARRTWOpenSectionRaw x
  let z := cf31ARRTWAmbientSection x.val
  let P : CF31A8AffineFrame b n → ℝ × ℝ := fun y => cf31ARRTWAmbientAerial y (G.src e)
  let Q : CF31A8AffineFrame b n → ℝ × ℝ := fun y => cf31ARRTWAmbientVertex y (G.dst e)
  have hP : ContDiff ℝ ⊤ P := cf31ARRTWAmbientAerial_contDiff31 _
  have hQ : ContDiff ℝ ⊤ Q := cf31ARRTWAmbientVertex_contDiff31 _
  have eq : cf31A8AffineOutput U = z := cf31ARRTWOpenSectionRaw_ambient31 x
  have pd : 0 < radius (P z - Q z) := by
    change 0 < radius (cf31ARRTWAmbientAerial z (G.src e) - cf31ARRTWAmbientVertex z (G.dst e))
    rw [← eq, cf31ARRTWAmbientAerial_raw31, cf31ARRTWAmbientVertex_raw31]
    exact (cf31ConfEdge_radii_pos G e U).1
  have pr : 0 < radius (bar (P z) - Q z) := by
    change 0 < radius (bar (cf31ARRTWAmbientAerial z (G.src e)) - cf31ARRTWAmbientVertex z (G.dst e))
    rw [← eq, cf31ARRTWAmbientAerial_raw31, cf31ARRTWAmbientVertex_raw31]
    exact (cf31ConfEdge_radii_pos G e U).2
  let a : CF31A8AffineFrame b n → ℝ × ℝ := fun y => cf31UnitPhase (P y-Q y)
  let c : CF31A8AffineFrame b n → ℝ × ℝ := fun y => bar (cf31UnitPhase (bar (P y)-Q y))
  have ha : ContDiffAt ℝ ⊤ a z :=
    (cf31UnitPhase_contDiffAt _ pd).comp z (hP.sub hQ).contDiffAt
  have hc₀ : ContDiffAt ℝ ⊤ (fun y => cf31UnitPhase (bar (P y)-Q y)) z :=
    (cf31UnitPhase_contDiffAt _ pr).comp z ((cf31Bar_contDiff.comp hP).sub hQ).contDiffAt
  have hc : ContDiffAt ℝ ⊤ c z := cf31Bar_contDiff.contDiffAt.comp z hc₀
  have ar : ContDiffAt ℝ ⊤ (fun y => (a y).1) z := contDiff_fst.contDiffAt.comp z ha
  have ai : ContDiffAt ℝ ⊤ (fun y => (a y).2) z := contDiff_snd.contDiffAt.comp z ha
  have cr : ContDiffAt ℝ ⊤ (fun y => (c y).1) z := contDiff_fst.contDiffAt.comp z hc
  have ci : ContDiffAt ℝ ⊤ (fun y => (c y).2) z := contDiff_snd.contDiffAt.comp z hc
  exact ((ar.mul cr).sub (ai.mul ci)).prodMk ((ai.mul cr).add (ar.mul ci))

theorem cf31ARRTWAmbientEdgePhase_chain31 (G : Graph b n) (e : Slot b n)
    (x : OpenChart ℝ b n) :
    fderiv ℝ (cf31ARRTWFirstAerialPhase G e) x.val =
      (fderiv ℝ (cf31ARRTWAmbientEdgePhase G e) (cf31ARRTWAmbientSection x.val)).comp
        (fderiv ℝ cf31ARRTWAmbientSection x.val) :=
  fderiv_comp' x.val ((cf31ARRTWAmbientEdgePhase_contDiffAt31 G e x).differentiableAt le_top)
    (cf31ARRTWAmbientSection_contDiff31.contDiffAt.differentiableAt le_top)

theorem cf31ARRTWAmbientEdgeForm_pullback31 (G : Graph b n) (e : Slot b n)
    (x : OpenChart ℝ b n) (v : Chart ℝ b n) :
    cf31CircleForm (cf31ARRTWAmbientEdgePhase G e (cf31ARRTWAmbientSection x.val))
      (fderiv ℝ (cf31ARRTWAmbientEdgePhase G e) (cf31ARRTWAmbientSection x.val)
        (fderiv ℝ cf31ARRTWAmbientSection x.val v)) / (2*Real.pi) =
      printedCFAngleForm31 x.val v (G.src e) (G.dst e) / (2*Real.pi) := by
  have chain := cf31ARRTWAmbientEdgePhase_chain31 G e x
  have matchDeriv := (cf31ARRTWFirstAerialPhase_hasFDerivAt31 G e x).fderiv
  change cf31CircleForm (cf31ARRTWFirstAerialPhase G e x.val)
      (((fderiv ℝ (cf31ARRTWAmbientEdgePhase G e) (cf31ARRTWAmbientSection x.val)).comp
        (fderiv ℝ cf31ARRTWAmbientSection x.val)) v) / (2*Real.pi) = _
  rw [← chain, matchDeriv, cf31ARRTWFirstAerialPhase_read31 G e x,
    cf31PrintedEdgePhase_fderivCircle G x v e]

#print axioms cf31ARRTWAmbientEdgePhase_contDiffAt31
#print axioms cf31ARRTWAmbientEdgePhase_chain31
#print axioms cf31ARRTWAmbientEdgeForm_pullback31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
