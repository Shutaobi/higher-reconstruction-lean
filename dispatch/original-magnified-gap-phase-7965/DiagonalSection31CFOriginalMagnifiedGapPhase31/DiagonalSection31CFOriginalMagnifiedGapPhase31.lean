import HigherReconstruction.DiagonalSection31CFOriginalForgetReadsHarmonicPhase31
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Cancel the positive magnifications of the actual two harmonic gaps,
separately for the direct and reflected source. Smoothness of the
remaining two Euclidean vectors at the chart center is enough; neither
uncancelled gap is required to be nonzero on the boundary. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle

variable {b n : ℕ}

def cf31ReducedGapPhase (a c : ℝ × ℝ) : ℝ × ℝ :=
  cf31PhaseMul (cf31UnitPhase a) (bar (cf31UnitPhase c))

private theorem cf31ReducedUnit_contDiffOn {N : Set (Chart ℝ b n)}
    (a : Chart ℝ b n → ℝ × ℝ) (ha : ContDiffOn ℝ 1 a N)
    (hra : ∀ x ∈ N, 0 < radius (a x)) :
    ContDiffOn ℝ 1 (fun x => cf31UnitPhase (a x)) N := by
  have hrad : ContDiffOn ℝ 1 (fun x => radius (a x)) N :=
    (ha.fst.mul ha.fst).add (ha.snd.mul ha.snd)
  have hs : ContDiffOn ℝ 1 (fun x => Real.sqrt (radius (a x))) N :=
    hrad.sqrt (fun x hx => (hra x hx).ne')
  have hp (x : Chart ℝ b n) (hx : x ∈ N) : Real.sqrt (radius (a x)) ≠ 0 :=
    (Real.sqrt_pos.2 (hra x hx)).ne'
  exact (ha.fst.fun_div hs hp).prodMk (ha.snd.fun_div hs hp)

theorem cf31ReducedGapPhase_contDiffOn31
    {N : Set (Chart ℝ b n)} (a c : Chart ℝ b n → ℝ × ℝ)
    (ha : ContDiffOn ℝ 1 a N) (hc : ContDiffOn ℝ 1 c N)
    (hra : ∀ x ∈ N, 0 < radius (a x)) (hrc : ∀ x ∈ N, 0 < radius (c x)) :
    ContDiffOn ℝ 1 (fun x => cf31ReducedGapPhase (a x) (c x)) N := by
  have A := cf31ReducedUnit_contDiffOn a ha hra
  have C := cf31ReducedUnit_contDiffOn c hc hrc
  exact ((A.fst.mul C.fst).sub (A.snd.mul C.snd.neg)).prodMk
    ((A.snd.mul C.fst).add (A.fst.mul C.snd.neg))

theorem cf31OriginalEdgePhase_afterGapMagnifications31 (G : Graph b n) (e : Slot b n)
    (U : CFConfPlus31 ℝ b n) (a c : ℝ × ℝ) (s t : ℝ)
    (hs : 0 < s) (ht : 0 < t) (ha : 0 < radius a) (hc : 0 < radius c)
    (hdir : U.air (G.src e) - cf31ConfVertex U (G.dst e) = s • a)
    (href : bar (U.air (G.src e)) - cf31ConfVertex U (G.dst e) = t • c) :
    cf31OrbitEdgePhase G e (Quotient.mk _ U) = cf31ReducedGapPhase a c := by
  rw [cf31OrbitEdgePhase_mk]
  change cf31PhaseMul
    (cf31UnitPhase (U.air (G.src e) - cf31ConfVertex U (G.dst e)))
    (bar (cf31UnitPhase (bar (U.air (G.src e)) - cf31ConfVertex U (G.dst e)))) =
    cf31ReducedGapPhase a c
  rw [hdir, href, cf31UnitPhase_pos_smul s hs a ha, cf31UnitPhase_pos_smul t ht c hc]
  rfl

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
end

#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.cf31ReducedGapPhase_contDiffOn31
#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.cf31OriginalEdgePhase_afterGapMagnifications31
