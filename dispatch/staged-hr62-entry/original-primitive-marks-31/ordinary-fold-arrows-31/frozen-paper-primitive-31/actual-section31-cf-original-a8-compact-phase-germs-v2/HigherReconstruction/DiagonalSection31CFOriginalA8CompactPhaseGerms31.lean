import HigherReconstruction.DiagonalSection31CFOriginalPrintPhaseFDeriv31
import HigherReconstruction.DiagonalSection31CFNormalizedA8WedgeEval31
import Mathlib.Analysis.Calculus.FDeriv.Congr

/-! Read the compact chart coefficient in the original A.8 graph order,
using the open germs of the same labelled harmonic phases. This uses
actual Fréchet derivatives, not an equality of angular degrees or an
assumed equality of top-form coefficients. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open Filter Topology
open scoped Classical

variable {b n : ℕ}

theorem cf31NormalizedA8WedgeEval_compactPhaseGerms31
    (G : Graph b n) (x : OpenChart ℝ b n) (y : Chart ℝ b n)
    (f : Chart ℝ b n → Chart ℝ b n) (F : Chart ℝ b n →L[ℝ] Chart ℝ b n)
    (Θ : Slot b n → Chart ℝ b n → ℝ × ℝ)
    (L : Slot b n → Chart ℝ b n →L[ℝ] ℝ × ℝ)
    (hx : x.val = f y)
    (hf : HasFDerivAt f F y)
    (hΘ : ∀ e, HasFDerivAt (Θ e) (L e) y)
    (hphase : ∀ e, Θ e =ᶠ[𝓝 y] (fun z => cf31PrintedEdgePhase G (f z) e)) :
    (Matrix.of (fun e j => cf31CircleForm (Θ e y) (L e (Pi.single j 1)) /
      (2 * Real.pi)) : Matrix (Slot b n) (Slot b n) ℝ).det =
      cf31NormalizedA8WedgeEval G (f y) (fun j => F (Pi.single j 1)) := by
  have hrow (e : Slot b n) (v : Chart ℝ b n) :
      cf31CircleForm (Θ e y) (L e v) =
        printedCFAngleForm31 (f y) (F v) (G.src e) (G.dst e) := by
    let p : Chart ℝ b n → ℝ × ℝ := fun z => cf31PrintedEdgePhase G z e
    have hDp : HasFDerivAt p (fderiv ℝ p (f y)) (f y) := by
      rw [← hx]
      exact ((cf31PrintedEdgePhase_contDiffAt G x e).differentiableAt le_top).hasFDerivAt
    have hgerm : Θ e =ᶠ[𝓝 y] p ∘ f := hphase e
    have hmem : y ∈ {z : Chart ℝ b n | Θ e z = (p ∘ f) z} :=
      mem_of_mem_nhds (s := {z : Chart ℝ b n | Θ e z = (p ∘ f) z}) hgerm
    have hval : Θ e y = p (f y) := hmem
    have hLin : L e = (fderiv ℝ p (f y)).comp F :=
      (hΘ e).unique ((hDp.comp y hf).congr_of_eventuallyEq hgerm)
    rw [hval, hLin]
    change cf31CircleForm (p (f y)) (fderiv ℝ p (f y) (F v)) = _
    rw [← hx]
    exact cf31PrintedEdgePhase_fderivCircle G x (F v) e
  unfold cf31NormalizedA8WedgeEval
  apply congrArg (fun M : Matrix (Slot b n) (Slot b n) ℝ => M.det)
  apply Matrix.ext
  intro e j
  exact congrArg (fun a : ℝ => a / (2 * Real.pi)) (hrow e (Pi.single j 1))

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31NormalizedA8WedgeEval_compactPhaseGerms31
