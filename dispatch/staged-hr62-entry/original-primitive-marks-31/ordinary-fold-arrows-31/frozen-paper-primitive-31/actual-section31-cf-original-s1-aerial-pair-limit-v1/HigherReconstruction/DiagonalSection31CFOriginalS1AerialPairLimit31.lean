import HigherReconstruction.DiagonalSection31CFOriginalS1PairCollarForget31
import HigherReconstruction.DiagonalSection31CFOriginalAerialCollisionSmooth31

/-! On the positive-radius germ of the very same two-aerial collar,
the original ordered forgetting phase tends to the direction seen
by the planar magnification. The names X and hX keep the full ordered
ground configuration; only the two old aerial labels are retained. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
namespace Star.TwoAerial
open scoped Topology
variable {m : ℕ}

theorem cf31OriginalS1Pair_phaseExtension (r : ℝ) (hr : 0 < r)
    (u : ℝ × ℝ) (hu : radius u = 1) (g : Fin m → ℝ)
    (X : OpenChart ℝ 1 m) (hX : X.val = chart r u.1 u.2 g)
    (G : Graph 1 m) (e : Slot 1 m) (hs : G.src e = 0) (ht : G.dst e = Sum.inl 1) :
    cf31AerialPairPhase
      (cf31ForgetAerialOrbit G e 1 ht
        ((cfOriginalConfAffineOrbitEquiv31 (K:=ℝ) (b:=1) (m:=m)).symm X)) =
      cf31AerialCollisionPhase r u := by
  have h := cf31OriginalPairCollar_sameForgetPhase r u g X hX G e 0 1 hs ht
  change cf31AerialPairPhase
      (cf31ForgetAerialOrbit G e 1 ht
        ((cfOriginalConfAffineOrbitEquiv31 (K:=ℝ) (b:=1) (m:=m)).symm X)) =
      cf31HarmonicPairPhase ((0:ℝ),1) (cf31AerialCollisionPoint r u) at h
  exact h.trans (cf31AerialCollisionPhase_read r hr u hu)

/-- The exact model for the one-sided limit; the ambient smooth extension
is used only to get continuity at the specified original magnitude 0. -/
theorem cf31OriginalS1Pair_phaseTendsto (u : ℝ × ℝ) :
    Filter.Tendsto (fun r : ℝ => cf31AerialCollisionPhase r u)
      (𝓝[Set.Ioi (0:ℝ)] (0:ℝ)) (𝓝 (u.2,-u.1)) := by
  let P : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun p => cf31AerialCollisionPhase p.1 p.2
  let q : ℝ → ℝ × (ℝ × ℝ) := fun r => (r,u)
  have hP : ContinuousAt P ((0:ℝ),u) := (cf31AerialCollisionPhase_contDiffAt u).continuousAt
  have hq : ContinuousAt q (0:ℝ) := (continuous_id.prodMk continuous_const).continuousAt
  have h : ContinuousAt (fun r : ℝ => cf31AerialCollisionPhase r u) 0 :=
    hP.comp hq
  rw [← cf31AerialCollisionPhase_boundary u]
  exact h.tendsto.mono_left nhdsWithin_le_nhds

#print axioms cf31OriginalS1Pair_phaseExtension
#print axioms cf31OriginalS1Pair_phaseTendsto
end Star.TwoAerial
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
end
