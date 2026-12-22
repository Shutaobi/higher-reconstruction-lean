import HigherReconstruction.DiagonalSection31CFOriginalForgetReadsHarmonicPhase31

/-! For the very same harmonic map of the eye, the AA flattening uses
the ordered pair and the AG flattening uses the included lower interval.
The phase reads consumed by the original A.8 atlas argument therefore
come from labelled forgetting squares rather than from a postulated
agreement of weights. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

theorem cf31OriginalA8_harmonicOpenReads_of_labelledMaps31
    {X E L : Type*} (G : Graph b n) (j : cf31OriginalOpenOrbit b n → X)
    (jAA : cf31OriginalOpenOrbit 1 0 → E) (jAG : cf31OriginalOpenOrbit 0 1 → L)
    (lower : L → E) (F : Slot b n → X → E) (p : E → ℝ × ℝ)
    (hFaa : ∀ (e : Slot b n) (i : Fin (b+1)) (h : G.dst e = Sum.inl i)
      (q : cf31OriginalOpenOrbit b n),
      F e (j q) = jAA (cf31ForgetAerialOrbit G e i h q))
    (hFag : ∀ (e : Slot b n) (i : Fin n) (_h : G.dst e = Sum.inr i)
      (q : cf31OriginalOpenOrbit b n),
      F e (j q) = lower (jAG (cf31ForgetGroundOrbit G e i q)))
    (hpaa : ∀ q : cf31OriginalOpenOrbit 1 0, p (jAA q) = cf31AerialPairPhase q)
    (hpag : ∀ q : cf31OriginalOpenOrbit 0 1, p (lower (jAG q)) = cf31GroundPairPhase q) :
    (∀ (e : Slot b n) (i : Fin (b+1)) (h : G.dst e = Sum.inl i)
      (q : cf31OriginalOpenOrbit b n), p (F e (j q)) =
      cf31AerialPairPhase (cf31ForgetAerialOrbit G e i h q)) ∧
    (∀ (e : Slot b n) (i : Fin n) (_h : G.dst e = Sum.inr i)
      (q : cf31OriginalOpenOrbit b n), p (F e (j q)) =
      cf31GroundPairPhase (cf31ForgetGroundOrbit G e i q)) := by
  refine ⟨?_, ?_⟩
  · intro e i h q
    exact (congrArg p (hFaa e i h q)).trans (hpaa (cf31ForgetAerialOrbit G e i h q))
  · intro e i h q
    exact (congrArg p (hFag e i h q)).trans (hpag (cf31ForgetGroundOrbit G e i q))

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31OriginalA8_harmonicOpenReads_of_labelledMaps31
