import HigherReconstruction.DiagonalSection31CFOriginalA8CornerSectorShrink31
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.ContinuousOn

/-! Obtain the pointwise phase extension on an original corner chart by
composing two distinct coordinate representatives: the actual labelled
forgetting map to the given eye and its harmonic circle map. The target
chart is centered at that eye point. No extension of their composite,
signed integral, or orientation is assumed. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

theorem cf31OriginalA8_cornerHarmonicLift31
    {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    (V : Set X) (C : Finset (Slot b n))
    (W : Set (cf31A8CornerSector C)) (c : V ≃ₜ W) (x : V)
    (F : X → E) (p : E → ℝ × ℝ)
    (B : Set E) (D : Set (ℝ × ℝ)) (d : B ≃ₜ D)
    (N : Set (Chart ℝ b n)) (M : Set (ℝ × ℝ))
    (T : Chart ℝ b n → ℝ × ℝ) (P : ℝ × ℝ → ℝ × ℝ)
    (hN : IsOpen N) (hM : IsOpen M) (hx : (c x).val.val ∈ N)
    (hT : ContDiffOn ℝ 1 T N) (hP : ContDiffOn ℝ 1 P M)
    (hnear : ∀ z : V, (c z).val.val ∈ N → F z.val ∈ B)
    (hTrep : ∀ (z : V) (hz : (c z).val.val ∈ N),
      T (c z).val.val = (d ⟨F z.val, hnear z hz⟩).val)
    (hPcenter : (d ⟨F x.val, hnear x hx⟩).val ∈ M)
    (hPrep : ∀ z : B, (d z).val ∈ M → P (d z).val = p z.val) :
    ∃ (O : Set (Chart ℝ b n)) (Θ : Chart ℝ b n → ℝ × ℝ),
      IsOpen O ∧ (c x).val.val ∈ O ∧ ContDiffOn ℝ 1 Θ O ∧
        ∀ z : V, (c z).val.val ∈ O → Θ (c z).val.val = p (F z.val) := by
  let O : Set (Chart ℝ b n) := N ∩ T ⁻¹' M
  have hO : IsOpen O := hT.continuousOn.isOpen_inter_preimage hN hM
  have hxM : T (c x).val.val ∈ M := by
    rw [hTrep x hx]
    exact hPcenter
  refine ⟨O, P ∘ T, hO, ⟨hx, hxM⟩, hP.comp_inter hT, ?_⟩
  intro z hz
  have hzN : (c z).val.val ∈ N := hz.1
  have hzM : T (c z).val.val ∈ M := hz.2
  let u : B := ⟨F z.val, hnear z hzN⟩
  have hread : T (c z).val.val = (d u).val := hTrep z hzN
  have hu : (d u).val ∈ M := by
    rw [← hread]
    exact hzM
  exact (congrArg P hread).trans (hPrep u hu)

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31OriginalA8_cornerHarmonicLift31
