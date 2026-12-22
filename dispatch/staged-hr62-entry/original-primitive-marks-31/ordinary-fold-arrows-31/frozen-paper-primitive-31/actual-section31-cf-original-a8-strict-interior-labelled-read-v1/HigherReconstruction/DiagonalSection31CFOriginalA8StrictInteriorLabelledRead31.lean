import HigherReconstruction.DiagonalSection31CFOriginalA8StrictAtlasInterior31

/-! The given published open orbit and its given corner charts determine
the *same* interior object and hence the precise parameterization to
which smooth oriented integration invariance must be applied. The only
result of this file is the pointwise read of that parameterization. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

theorem cf31OriginalA8_strictInteriorReadsPrintedPhase31
    {X ι : Type*} [TopologicalSpace X] (G : Graph b n)
    (j : cf31OriginalOpenOrbit b n → X) (θ : Slot b n → X → ℝ × ℝ)
    (hAA : ∀ (e : Slot b n) (i : Fin (b+1)) (h : G.dst e = Sum.inl i)
      (q : cf31OriginalOpenOrbit b n), θ e (j q) =
      cf31AerialPairPhase (cf31ForgetAerialOrbit G e i h q))
    (hAG : ∀ (e : Slot b n) (i : Fin n) (_h : G.dst e = Sum.inr i)
      (q : cf31OriginalOpenOrbit b n), θ e (j q) =
      cf31GroundPairPhase (cf31ForgetGroundOrbit G e i q))
    (V : ι → Set X) (C : ι → Finset (Slot b n))
    (W : (i : ι) → Set (cf31A8CornerSector (C i)))
    (c : (i : ι) → V i ≃ₜ W i) (hj : Topology.IsEmbedding j)
    (hV : ∀ i, IsOpen (V i)) (hc : (⋃ i, V i) = Set.univ)
    (hi : ∀ i (z : V i),
      (c i z).val.val ∈ cf31A8CornerStrict (C i) ↔ z.val ∈ Set.range j) :
    IsOpen (cf31OriginalA8StrictAtlasLocus V C W c) ∧
      ∃ H : OpenChart ℝ b n ≃ₜ cf31OriginalA8StrictAtlasLocus V C W c,
        (∀ x, (H x).val =
          j ((cfOriginalConfAffineOrbitEquiv31 (K := ℝ) (b := b) (m := n)).symm x)) ∧
        ∀ (e : Slot b n) (x : OpenChart ℝ b n), θ e (H x).val = cf31PrintedEdgePhase G x.val e := by
  obtain ⟨ho, H, hH⟩ := cf31OriginalA8_nativeSliceToStrictInterior31 j V C W c hj hV hc hi
  refine ⟨ho, H, hH, ?_⟩
  intro e x
  let χ := cfOriginalConfAffineOrbitEquiv31 (K := ℝ) (b := b) (m := n)
  let q := χ.symm x
  have hg : θ e (j q) = cf31OrbitEdgePhase G e q := by
    cases h : G.dst e with
    | inl i => exact (hAA e i h q).trans (cf31ForgetAerialOrbit_phase G e i h q)
    | inr i => exact (hAG e i h q).trans (cf31ForgetGroundOrbit_phase G e i h q)
  have he : cf31OrbitEdgePhase G e q = cf31PrintedEdgePhase G x.val e := by
    change cf31PrintedEdgePhase G (χ (χ.symm x)).val e = cf31PrintedEdgePhase G x.val e
    rw [χ.apply_symm_apply]
  calc
    θ e (H x).val = θ e (j q) := congrArg (θ e) (hH x)
    _ = cf31OrbitEdgePhase G e q := hg
    _ = cf31PrintedEdgePhase G x.val e := he

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31OriginalA8_strictInteriorReadsPrintedPhase31
