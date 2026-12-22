import HigherReconstruction.DiagonalSection31CFOriginalDoubledOpenCoordinates31
import HigherReconstruction.DiagonalSection31CFOriginalOrbitHarmonicPhase31
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The actual harmonic circle phase is a polynomial in two
ordered direction coordinates of the doubled configuration. This
description uses the real target label in the AG case, not a second
aerial vertex tending to an unspecified lower-interval point. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle

variable {b n : ℕ}

def cf31DoublePhaseTargetLabel (G : Graph b n) (e : Slot b n) : CFDoubleLabels31 b n :=
  match G.dst e with
  | .inl i => .inl i
  | .inr j => .inr (.inr j)

def cf31DoublePhaseDirectPair (G : Graph b n) (e : Slot b n) : CFDoubleOpenPair31 b n :=
  ⟨(.inl (G.src e), cf31DoublePhaseTargetLabel G e), by
    intro he
    cases h : G.dst e with
    | inl i =>
      have he' := he
      unfold cf31DoublePhaseTargetLabel at he'
      rw [h] at he'
      exact G.proper e (h.trans (congrArg (fun j : Fin (b+1) => (Sum.inl j : Vertex b n))
        (Sum.inl.inj he').symm))
    | inr _ =>
      have he' := he
      unfold cf31DoublePhaseTargetLabel at he'
      rw [h] at he'
      cases he'⟩

def cf31DoublePhaseReflectedPair (G : Graph b n) (e : Slot b n) :
    CFDoubleOpenPair31 b n :=
  ⟨(.inr (.inl (G.src e)), cf31DoublePhaseTargetLabel G e), by
    intro he
    cases h : G.dst e with
    | inl _ =>
      have he' := he
      unfold cf31DoublePhaseTargetLabel at he'
      rw [h] at he'
      cases he'
    | inr j =>
      have he' := he
      unfold cf31DoublePhaseTargetLabel at he'
      rw [h] at he'
      have h' : (Sum.inl (G.src e) : Fin (b+1) ⊕ Fin n) = Sum.inr j := Sum.inr.inj he'
      cases h'⟩

def cf31DoubleHarmonicPhase (G : Graph b n) (e : Slot b n)
    (z : CFDoubleOpenCoordinates31 b n) : ℝ × ℝ :=
  cf31PhaseMul (z.1 (cf31DoublePhaseDirectPair G e))
    (bar (z.1 (cf31DoublePhaseReflectedPair G e)))

private theorem cf31DoublePhaseTargetLabel_read (G : Graph b n) (e : Slot b n)
    (U : CFConfPlus31 ℝ b n) :
    cf31DoubleOpenPoint U (cf31DoublePhaseTargetLabel G e) = cf31ConfVertex U (G.dst e) := by
  unfold cf31DoublePhaseTargetLabel
  cases G.dst e <;> rfl

theorem cf31DoubleHarmonicPhase_coordinateRead31 (G : Graph b n) (e : Slot b n)
    (U : CFConfPlus31 ℝ b n) :
    cf31DoubleHarmonicPhase G e (cf31DoubleOpenCoordinates U) = cf31ConfEdgePhase G e U := by
  change cf31PhaseMul
    (cf31UnitPhase (U.air (G.src e) - cf31DoubleOpenPoint U (cf31DoublePhaseTargetLabel G e)))
    (bar (cf31UnitPhase
      (bar (U.air (G.src e)) - cf31DoubleOpenPoint U (cf31DoublePhaseTargetLabel G e)))) =
    cf31HarmonicPairPhase (U.air (G.src e)) (cf31ConfVertex U (G.dst e))
  unfold cf31HarmonicPairPhase
  rw [cf31DoublePhaseTargetLabel_read G e U]

theorem cf31DoubleHarmonicPhase_coordinateContinuous31 (G : Graph b n) (e : Slot b n) :
    Continuous (cf31DoubleHarmonicPhase G e) := by
  have a : Continuous (fun z : CFDoubleOpenCoordinates31 b n =>
      z.1 (cf31DoublePhaseDirectPair G e)) :=
    (continuous_apply (cf31DoublePhaseDirectPair G e)).comp continuous_fst
  have r : Continuous (fun z : CFDoubleOpenCoordinates31 b n =>
      z.1 (cf31DoublePhaseReflectedPair G e)) :=
    (continuous_apply (cf31DoublePhaseReflectedPair G e)).comp continuous_fst
  have b' : Continuous (bar : ℝ × ℝ → ℝ × ℝ) := continuous_fst.prodMk continuous_snd.neg
  have c := b'.comp r
  have h₁ := (a.fst.mul c.fst).sub (a.snd.mul c.snd)
  have h₂ := (a.snd.mul c.fst).add (a.fst.mul c.snd)
  exact h₁.prodMk h₂

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
end

#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.cf31DoubleHarmonicPhase_coordinateRead31
#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.cf31DoubleHarmonicPhase_coordinateContinuous31
