import HigherReconstruction.DiagonalSection31CFOriginalA8GivenCornerAtlasNativeL131
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-! Apply the actual labelled-atlas argument using the genuine Fréchet
derivative of each phase and transition. The compact corner input is
ordinary C¹ extension to an ambient open neighborhood of the given
corner chart, not the continuity of some unrelated proposed columns.
No orientation condition is necessary for L¹. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open MeasureTheory

variable {b n : ℕ}

theorem cf31OriginalA8_nativeL1_of_givenC1CornerAtlas31
    {X ι : Type*} [TopologicalSpace X] [CompactSpace X] (G : Graph b n)
    (j : cf31OriginalOpenOrbit b n → X) (θ : Slot b n → X → ℝ × ℝ)
    (hAA : ∀ (e : Slot b n) (i : Fin (b+1)) (h : G.dst e = Sum.inl i)
      (q : cf31OriginalOpenOrbit b n), θ e (j q) =
      cf31AerialPairPhase (cf31ForgetAerialOrbit G e i h q))
    (hAG : ∀ (e : Slot b n) (i : Fin n) (_h : G.dst e = Sum.inr i)
      (q : cf31OriginalOpenOrbit b n), θ e (j q) =
      cf31GroundPairPhase (cf31ForgetGroundOrbit G e i q))
    (V : ι → Set X) (C : ι → Finset (Slot b n))
    (W : (i : ι) → Set (cf31A8CornerSector (C i))) (c : (i : ι) → V i ≃ₜ W i)
    (f : ι → Chart ℝ b n → Chart ℝ b n)
    (Θ : ι → Slot b n → Chart ℝ b n → ℝ × ℝ)
    (N : ι → Slot b n → Set (Chart ℝ b n))
    (hV : ∀ i, IsOpen (V i)) (hW : ∀ i, IsOpen (W i)) (hc : (⋃ i, V i) = Set.univ)
    (hint : ∀ i (z : V i), (c i z).val.val ∈ cf31A8CornerStrict (C i) ↔
      z.val ∈ Set.range j)
    (hf : ∀ i (q : cf31OriginalOpenOrbit b n) (hq : j q ∈ V i),
      f i (c i ⟨j q, hq⟩).val.val =
        ((cfOriginalConfAffineOrbitEquiv31 (K := ℝ) (b := b) (m := n)) q).val)
    (hrep : ∀ i (z : V i) (e : Slot b n), Θ i e (c i z).val.val = θ e z.val)
    (htrans : ∀ i y, y ∈ cf31A8CornerChartRange31 (C i) (W i) →
      y ∈ cf31A8CornerStrict (C i) → DifferentiableAt ℝ (f i) y)
    (hN : ∀ i e, IsOpen (N i e))
    (hWsub : ∀ i e, cf31A8CornerChartRange31 (C i) (W i) ⊆ N i e)
    (hphase : ∀ i e, ContDiffOn ℝ 1 (Θ i e) (N i e)) :
    Integrable (printedCFPerEdgeNormalizedDensity31 (2 * Real.pi) G) (actualRealChartVolume31 b n) ∧
      cf31ActualOpenA8AbsoluteMeasure G Set.univ < ⊤ := by
  refine cf31OriginalA8_nativeL1_of_givenLabelledCornerAtlas31 G j θ hAA hAG V C W c f
    (fun i => fderiv ℝ (f i)) Θ (fun i e => fderiv ℝ (Θ i e)) hV hW hc hint hf hrep
    ?_ ?_ ?_ ?_
  · intro i y hy hs
    exact (htrans i y hy hs).hasFDerivAt
  · intro i y hy _ e
    exact ((hphase i e).contDiffAt ((hN i e).mem_nhds (hWsub i e hy))).differentiableAt_one.hasFDerivAt
  · intro i e
    exact (hphase i e).continuousOn.mono (hWsub i e)
  · intro i e q
    exact (((hphase i e).continuousOn_fderiv_of_isOpen (hN i e) le_rfl).clm_apply
      (continuousOn_const : ContinuousOn (fun _ : Chart ℝ b n => Pi.single q (1 : ℝ))
        (N i e))).mono (hWsub i e)

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31OriginalA8_nativeL1_of_givenC1CornerAtlas31
