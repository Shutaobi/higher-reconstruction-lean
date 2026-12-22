import HigherReconstruction.DiagonalSection31CFPrintedEdgeCirclePullback31

/-! The actual printed phase lands in the unit circle, not merely in the
ambient plane with a chosen one-form; no argument lift has been chosen. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
variable {b m : ℕ}

private theorem cf31Radius_mul_original (a d : ℝ × ℝ) :
    radius (cf31PhaseMul a d) = radius a * radius d := by
  change (a.1*d.1-a.2*d.2)*(a.1*d.1-a.2*d.2) +
    (a.2*d.1+a.1*d.2)*(a.2*d.1+a.1*d.2) =
      (a.1*a.1+a.2*a.2)*(d.1*d.1+d.2*d.2)
  ring

private theorem cf31Radius_conj_original (z : ℝ × ℝ) : radius (bar z) = radius z := by
  change z.1*z.1 + (-z.2)*(-z.2) = z.1*z.1+z.2*z.2
  rw [neg_mul_neg]

theorem cf31PrintedEdgePhase_radius (G : Graph b m) (x : OpenChart ℝ b m) (e : Slot b m) :
    radius (cf31PrintedEdgePhase G x.val e) = 1 := by
  unfold cf31PrintedEdgePhase
  rw [cf31Radius_mul_original, cf31Radius_conj_original,
    cf31UnitPhase_radius _ (printedCF_directRadius_pos31 G x e),
    cf31UnitPhase_radius _ (printedCF_reflectedRadius_pos31 G x e), mul_one]

def cf31PrintedEdgeCircle (G : Graph b m) (x : OpenChart ℝ b m) (e : Slot b m) :
    {z : ℝ × ℝ // radius z = 1} :=
  ⟨cf31PrintedEdgePhase G x.val e, cf31PrintedEdgePhase_radius G x e⟩

#print axioms cf31PrintedEdgePhase_radius
#print axioms cf31PrintedEdgeCircle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
end
