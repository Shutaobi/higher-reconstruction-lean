import HigherReconstruction.DiagonalSection31CFOriginalA5GroundPairPhaseExtension31
import HigherReconstruction.DiagonalSection31CFOriginalPrintPhaseFDeriv31
import HigherReconstruction.DiagonalSection31ActualRealChartDomain31
import Mathlib.Analysis.Calculus.FDeriv.Congr

/-! Tangent to the actual ρ=0 two-ground-point face, use z ↦ (z,0)
in the same published collar. The interior comparison is along the
genuine positive-scale approach for every sufficiently near outer z.
Both restricted differentials are derived from this germ, not inferred
from equality of the two phase values at a single point. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open Filter Topology

variable {b n : ℕ}

def cf31A5GroundPairZeroSection (b n : ℕ) :
    Chart ℝ b n →L[ℝ] (Chart ℝ b n × ℝ) :=
  (ContinuousLinearMap.id ℝ (Chart ℝ b n)).prod (0 : Chart ℝ b n →L[ℝ] ℝ)

theorem cf31A5GroundPairTangentWitness31
    (l : Fin n) (G : Graph b n) (e : Slot b n) (he : G.dst e = Sum.inr l)
    (x : OpenChart ℝ b n) (U : Set (Chart ℝ b n)) (hU : IsOpen U) (hx : x.val ∈ U)
    (hchart : U ⊆ actualRealChartDomain31 b n)
    (Θ₁ Θ₂ : Chart ℝ b n × ℝ → ℝ × ℝ)
    (L₁ L₂ : (Chart ℝ b n × ℝ) →L[ℝ] ℝ × ℝ)
    (h₁ : HasFDerivAt Θ₁ L₁ (x.val, 0)) (h₂ : HasFDerivAt Θ₂ L₂ (x.val, 0))
    (hcont₁ : ∀ z ∈ U, ContinuousWithinAt (fun ρ => Θ₁ (z, ρ)) (Set.Ioi (0 : ℝ)) 0)
    (hcont₂ : ∀ z ∈ U, ContinuousWithinAt (fun ρ => Θ₂ (z, ρ)) (Set.Ioi (0 : ℝ)) 0)
    (hread₁ : ∀ z ∈ U, (fun ρ => Θ₁ (z, ρ)) =ᶠ[𝓝[Set.Ioi (0 : ℝ)] 0]
      (fun ρ => cf31A5GroundPairOriginalPhase l (G.src e) l.castSucc (z, ρ)))
    (hread₂ : ∀ z ∈ U, (fun ρ => Θ₂ (z, ρ)) =ᶠ[𝓝[Set.Ioi (0 : ℝ)] 0]
      (fun ρ => cf31A5GroundPairOriginalPhase l (G.src e) l.succ (z, ρ))) :
    (∀ v : Chart ℝ b n,
      cf31CircleForm (Θ₁ (x.val, 0)) (L₁ (v, 0)) = printedCFAngleForm31 x.val v (G.src e) (G.dst e)) ∧
    (∀ v : Chart ℝ b n,
      cf31CircleForm (Θ₂ (x.val, 0)) (L₂ (v, 0)) = printedCFAngleForm31 x.val v (G.src e) (G.dst e)) := by
  let E := cf31A5GroundPairZeroSection b n
  let P (z : Chart ℝ b n) := cf31PrintedEdgePhase G z e
  have hnear : ∀ᶠ z in 𝓝 x.val, z ∈ U := hU.mem_nhds hx
  have hval (z : Chart ℝ b n) (hz : z ∈ U) :
      Θ₁ (z, 0) = P z ∧ Θ₂ (z, 0) = P z := by
    have ho : z ∈ actualRealChartDomain31 b n := hchart hz
    let z' : OpenChart ℝ b n := ⟨z, ho.1, ho.2.1, ho.2.2⟩
    have ha₁ := cf31A5GroundPairPhaseExtension_zero31 l (G.src e) l.castSucc z'
      Θ₁ (hcont₁ z hz) (hread₁ z hz)
    have ha₂ := cf31A5GroundPairPhaseExtension_zero31 l (G.src e) l.succ z'
      Θ₂ (hcont₂ z hz) (hread₂ z hz)
    have hP : P z = cf31HarmonicPairPhase (aerial z (G.src e)) (z (.inr l), 0) := by
      change cf31HarmonicPairPhase (aerial z (G.src e)) (point z (G.dst e)) = _
      rw [he]
    obtain ⟨hl, hr⟩ := cf31A5GroundPairExpand_read31 l z 0
    refine ⟨ha₁.trans ?_, ha₂.trans ?_⟩
    · change cf31HarmonicPairPhase (aerial z (G.src e))
        ((cf31A5GroundPairExpand l z 0) (.inr l.castSucc), 0) = P z
      rw [hl, hP]
    · change cf31HarmonicPairPhase (aerial z (G.src e))
        ((cf31A5GroundPairExpand l z 0) (.inr l.succ), 0) = P z
      rw [hr, add_zero, hP]
  have hg₁ : P =ᶠ[𝓝 x.val] Θ₁ ∘ E :=
    Filter.Eventually.mono hnear fun z hz => (hval z hz).1.symm
  have hg₂ : P =ᶠ[𝓝 x.val] Θ₂ ∘ E :=
    Filter.Eventually.mono hnear fun z hz => (hval z hz).2.symm
  have hE : HasFDerivAt (fun z => E z) E x.val := E.hasFDerivAt
  have hc₁ : HasFDerivAt (Θ₁ ∘ E) (L₁.comp E) x.val := h₁.comp x.val hE
  have hc₂ : HasFDerivAt (Θ₂ ∘ E) (L₂.comp E) x.val := h₂.comp x.val hE
  have hf₁ := (hc₁.congr_of_eventuallyEq hg₁).fderiv
  have hf₂ := (hc₂.congr_of_eventuallyEq hg₂).fderiv
  have hvalue := hval x.val hx
  constructor
  · intro v
    have hf : fderiv ℝ P x.val v = L₁ (v, 0) :=
      congrArg (fun f : Chart ℝ b n →L[ℝ] ℝ × ℝ => f v) hf₁
    rw [hvalue.1, ← hf]
    exact cf31PrintedEdgePhase_fderivCircle G x v e
  · intro v
    have hf : fderiv ℝ P x.val v = L₂ (v, 0) :=
      congrArg (fun f : Chart ℝ b n →L[ℝ] ℝ × ℝ => f v) hf₂
    rw [hvalue.2, ← hf]
    exact cf31PrintedEdgePhase_fderivCircle G x v e

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31A5GroundPairTangentWitness31
