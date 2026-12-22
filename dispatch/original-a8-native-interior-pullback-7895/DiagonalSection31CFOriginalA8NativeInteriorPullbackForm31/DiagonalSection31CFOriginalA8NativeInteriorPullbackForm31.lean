import HigherReconstruction.DiagonalSection31CFOriginalA8CompactCoefficientRead31
import HigherReconstruction.HRMarkedCFOriginalOpenChartLine31
import Mathlib.Analysis.Calculus.FDeriv.Congr

/-! The form match on the whole ordinary first-aerial chart, before
transferring integrals. Its only comparison hypothesis is the
pointwise read of the actual labelled phase on the original open
domain, as supplied by the object-level theorem. The chain rule
and determinant, not a presumed equality of wedges, produce the
pulled-back normalized top form on every tangent frame. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open Filter Topology
open scoped Classical

variable {b n : ℕ}

theorem cf31OriginalA8_nativePullbackPhaseFDeriv31
    (G : Graph b n) (Θ : Slot b n → Chart ℝ b n → ℝ × ℝ)
    (hΘ : ∀ (e : Slot b n) (x : OpenChart ℝ b n),
      Θ e x.val = cf31PrintedEdgePhase G x.val e)
    (x : OpenChart ℝ b n) (e : Slot b n) :
    HasFDerivAt (Θ e)
      (fderiv ℝ (fun y : Chart ℝ b n => cf31PrintedEdgePhase G y e) x.val) x.val := by
  let p : Chart ℝ b n → ℝ × ℝ := fun y => cf31PrintedEdgePhase G y e
  have hD : HasFDerivAt p (fderiv ℝ p x.val) x.val :=
    ((cf31PrintedEdgePhase_contDiffAt G x e).differentiableAt le_top).hasFDerivAt
  have hU : IsOpen (cfOriginalOpenChartDomain31 ℝ b n) :=
    cfOriginalOpenChartDomain_open31 (K := ℝ) (b := b) (m := n)
  have hx : x.val ∈ cfOriginalOpenChartDomain31 ℝ b n := x.property
  have hu : ∀ᶠ y in 𝓝 x.val, y ∈ cfOriginalOpenChartDomain31 ℝ b n := hU.mem_nhds hx
  have eg : Θ e =ᶠ[𝓝 x.val] p :=
    Filter.Eventually.mono hu fun y hy => hΘ e ⟨y, hy⟩
  exact hD.congr_of_eventuallyEq eg

theorem cf31OriginalA8_nativePullbackForm31
    (G : Graph b n) (Θ : Slot b n → Chart ℝ b n → ℝ × ℝ)
    (hΘ : ∀ (e : Slot b n) (x : OpenChart ℝ b n),
      Θ e x.val = cf31PrintedEdgePhase G x.val e)
    (x : OpenChart ℝ b n) (v : Slot b n → Chart ℝ b n) :
    (Matrix.of (fun e j => cf31CircleForm (Θ e x.val)
      (fderiv ℝ (Θ e) x.val (v j)) / (2 * Real.pi)) : Matrix (Slot b n) (Slot b n) ℝ).det =
      cf31NormalizedA8WedgeEval G x.val v := by
  unfold cf31NormalizedA8WedgeEval
  apply congrArg (fun M : Matrix (Slot b n) (Slot b n) ℝ => M.det)
  apply Matrix.ext
  intro e j
  have hD := (cf31OriginalA8_nativePullbackPhaseFDeriv31 G Θ hΘ x e).fderiv
  change cf31CircleForm (Θ e x.val) (fderiv ℝ (Θ e) x.val (v j)) / (2 * Real.pi) =
    printedCFAngleForm31 x.val (v j) (G.src e) (G.dst e) / (2 * Real.pi)
  rw [hD, hΘ e x, cf31PrintedEdgePhase_fderivCircle G x (v j) e]

theorem cf31OriginalA8_nativePullbackCoefficient31
    (G : Graph b n) (Θ : Slot b n → Chart ℝ b n → ℝ × ℝ)
    (hΘ : ∀ (e : Slot b n) (x : OpenChart ℝ b n),
      Θ e x.val = cf31PrintedEdgePhase G x.val e)
    (x : OpenChart ℝ b n) :
    cf31OriginalA8CompactPhaseCoefficient31 Θ (fun e => fderiv ℝ (Θ e)) x.val =
      cf31AmbientNormalizedA8 G x.val :=
  (cf31OriginalA8_nativePullbackForm31 G Θ hΘ x (fun j => Pi.single j 1)).trans
    (by rfl)

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31OriginalA8_nativePullbackPhaseFDeriv31
#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31OriginalA8_nativePullbackForm31
#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31OriginalA8_nativePullbackCoefficient31
