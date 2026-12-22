import HigherReconstruction.DiagonalSection31CFOriginalMagnifiedGapPhase31
import HigherReconstruction.DiagonalSection31CFOriginalA8CornerSectorShrink31
import Mathlib.Topology.ContinuousOn

/-! A genuine chartwise C¹ phase extension is constructed from the two
actual doubled gap factorizations at a fixed original chart center.
Neither the scale functions nor the raw representative selector need
extend to the face. The smooth residual vectors and nonzero central
radii do; they are the local data to read from the published magnifying
charts. No phase extension or boundary value is assumed. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

theorem cf31OriginalA8_harmonicGerm_of_magnifiedGaps31
    {X : Type*} [TopologicalSpace X] (G : Graph b n) (e : Slot b n)
    (j : cf31OriginalOpenOrbit b n → X)
    (V : Set X) (C : Finset (Slot b n))
    (W : Set (cf31A8CornerSector C)) (c : V ≃ₜ W) (x : V)
    (N : Set (Chart ℝ b n)) (hN : IsOpen N) (hx : (c x).val.val ∈ N)
    (A B : Chart ℝ b n → ℝ × ℝ)
    (hA : ContDiffOn ℝ 1 A N) (hB : ContDiffOn ℝ 1 B N)
    (ha : 0 < radius (A (c x).val.val)) (hb : 0 < radius (B (c x).val.val))
    (hgaps : ∀ (U : CFConfPlus31 ℝ b n) (hU : j (Quotient.mk _ U) ∈ V),
      let y := (c ⟨j (Quotient.mk _ U), hU⟩).val.val
      y ∈ N → ∃ (s t : ℝ), 0 < s ∧ 0 < t ∧
        U.air (G.src e) - cf31ConfVertex U (G.dst e) = s • A y ∧
        bar (U.air (G.src e)) - cf31ConfVertex U (G.dst e) = t • B y) :
    ∃ (O : Set (Chart ℝ b n)) (Θ : Chart ℝ b n → ℝ × ℝ),
      IsOpen O ∧ (c x).val.val ∈ O ∧ ContDiffOn ℝ 1 Θ O ∧
      ∀ (U : CFConfPlus31 ℝ b n) (hU : j (Quotient.mk _ U) ∈ V),
        let y := (c ⟨j (Quotient.mk _ U), hU⟩).val.val
        y ∈ O → Θ y = cf31OrbitEdgePhase G e (Quotient.mk _ U) := by
  let L : Set ℝ := Set.Ioi 0
  let ra : Chart ℝ b n → ℝ := fun y => radius (A y)
  let rb : Chart ℝ b n → ℝ := fun y => radius (B y)
  let O : Set (Chart ℝ b n) := (N ∩ ra ⁻¹' L) ∩ (N ∩ rb ⁻¹' L)
  have hrad : Continuous (radius : ℝ × ℝ → ℝ) :=
    (continuous_fst.mul continuous_fst).add (continuous_snd.mul continuous_snd)
  have hra : ContinuousOn ra N := hrad.comp_continuousOn hA.continuousOn
  have hrb : ContinuousOn rb N := hrad.comp_continuousOn hB.continuousOn
  have hl : IsOpen L := isOpen_Ioi
  have ho : IsOpen O := (hra.isOpen_inter_preimage hN hl).inter (hrb.isOpen_inter_preimage hN hl)
  have hsub : O ⊆ N := fun _ hy => hy.1.1
  have ham (y : Chart ℝ b n) (hy : y ∈ O) : 0 < radius (A y) := hy.1.2
  have hbm (y : Chart ℝ b n) (hy : y ∈ O) : 0 < radius (B y) := hy.2.2
  refine ⟨O, (fun y => cf31ReducedGapPhase (A y) (B y)), ho, ⟨⟨hx, ha⟩, ⟨hx,hb⟩⟩,
    cf31ReducedGapPhase_contDiffOn31 A B (hA.mono hsub) (hB.mono hsub) ham hbm, ?_⟩
  intro U hU
  dsimp only
  intro hy
  let y := (c ⟨j (Quotient.mk _ U), hU⟩).val.val
  have hmem : y ∈ O := hy
  obtain ⟨s,t,hs,ht,hd,hr⟩ := hgaps U hU (hsub hmem)
  exact (cf31OriginalEdgePhase_afterGapMagnifications31 G e U (A y) (B y) s t
    hs ht (ham y hmem) (hbm y hmem) hd hr).symm

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31OriginalA8_harmonicGerm_of_magnifiedGaps31
