import HigherReconstruction.DiagonalSection31CFOriginalForgetReadsHarmonicPhase31
import Mathlib.Topology.Neighborhoods

/-! The actual compact marked forgetting restrictions give the open
germs used by the A.8 coefficient read. The retained ordered aerial
pair and retained ground label are the previously checked native
orbit maps, not alternative phases or an equality of integrated classes. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open Filter Topology

variable {b n : ℕ}

theorem cf31OriginalA8_labelledForgetPhaseGerm31
    {X : Type*} (G : Graph b n)
    (ι : cf31OriginalOpenOrbit b n → X)
    (θ : Slot b n → X → ℝ × ℝ)
    (hAA : ∀ (e : Slot b n) (i : Fin (b+1)) (h : G.dst e = Sum.inl i)
      (q : cf31OriginalOpenOrbit b n),
      θ e (ι q) = cf31AerialPairPhase (cf31ForgetAerialOrbit G e i h q))
    (hAG : ∀ (e : Slot b n) (i : Fin n) (_h : G.dst e = Sum.inr i)
      (q : cf31OriginalOpenOrbit b n),
      θ e (ι q) = cf31GroundPairPhase (cf31ForgetGroundOrbit G e i q))
    (U : Set (Chart ℝ b n)) (f : Chart ℝ b n → Chart ℝ b n)
    (o : U → cf31OriginalOpenOrbit b n)
    (hcoord : ∀ z : U,
      ((cfOriginalConfAffineOrbitEquiv31 (K := ℝ) (b := b) (m := n)) (o z)).val = f z.val)
    (Θ : Slot b n → Chart ℝ b n → ℝ × ℝ)
    (hrep : ∀ (z : U) (e : Slot b n), Θ e z.val = θ e (ι (o z)))
    (hU : IsOpen U) {y : Chart ℝ b n} (hy : y ∈ U) (e : Slot b n) :
    Θ e =ᶠ[𝓝 y] (fun z => cf31PrintedEdgePhase G (f z) e) := by
  have hmem : ∀ᶠ z in 𝓝 y, z ∈ U := hU.mem_nhds hy
  refine Filter.Eventually.mono hmem fun z hz => ?_
  let q : cf31OriginalOpenOrbit b n := o ⟨z, hz⟩
  have e₁ : Θ e z = θ e (ι q) := hrep ⟨z, hz⟩ e
  have e₂ : cf31OrbitEdgePhase G e q = cf31PrintedEdgePhase G (f z) e :=
    congrArg (fun x : Chart ℝ b n => cf31PrintedEdgePhase G x e) (hcoord ⟨z, hz⟩)
  have eo : θ e (ι q) = cf31OrbitEdgePhase G e q := by
    cases h : G.dst e with
    | inl i => exact (hAA e i h q).trans (cf31ForgetAerialOrbit_phase G e i h q)
    | inr i => exact (hAG e i h q).trans (cf31ForgetGroundOrbit_phase G e i h q)
  exact e₁.trans (eo.trans e₂)

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
end

#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.cf31OriginalA8_labelledForgetPhaseGerm31
