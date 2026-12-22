import HigherReconstruction.PeifferNodeThree
import HigherReconstruction.PeifferOmegaCriterion

/-! # The node is recognized with only a target-side residue computation
The algebra isomorphism φ is fixed. There is no source AR-duality,
source-locus or orbit-equality premise. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined
open HHPrimitive PeifferLinear PeifferBridge TwoTerm
open ResidueDual IsLocalRing
universe u
attribute [local instance] Series.isLocal Series.isNoetherian
variable {k Λ Γ : Type u} [Field k] [Ring Λ] [Ring Γ] [Algebra k Λ] [Algebra k Γ]
  (W : HAdjoin.Data k Λ) [Nontrivial W.words.fragment.H0]
  (Z : HAdjoin.Data k Γ) [Nontrivial Z.words.fragment.H0]
  (φ : W.words.fragment.H0 ≃ₐ[k] Z.words.fragment.H0)
  (c : Node.Computation W.words)
  {S : Type u} [Ring S] [Algebra (O k) S] [Algebra k S] [IsScalarTower k (O k) S]
  (G : Parameter k Z.words.fragment.H0 S)
  {r : (balanced Z).Choice}
  (q : Coefficients (balanced Z) r G.actions)
set_option maxHeartbeats 900000

include c q in
theorem window_from_power : windowOver W Z φ := by
  let s := c.exists_sections.some
  let F := powerParam W c
  exact (first_omega W Z φ F G (F.intrinsic G φ)
    (nodeCoefficients W c s) q s r).mpr (Node.orbit_curve F c.even G φ _ _)

variable (T : Type u) [CommRing T] [Algebra k T] [Algebra T Λ] [IsScalarTower k T Λ]
  [IsLocalRing T] [Nontrivial Λ] [Module.Finite T Λ] [IsNoetherianRing T]
  [IsAdicComplete (maximalIdeal T) T]
  (a : Inputs W T) (b₃ : COS.ThreeData (presentation Z))
  (roots : Block.RootCondition k)
  (residue : Function.Surjective (algebraMap k (T ⧸ maximalIdeal T)))
  (cos : COS.HasEnvelope a.transfer.M a.transfer.m)

include c q b₃ roots residue cos in
theorem from_power : fullOver W Z φ := by
  haveI : Module.Finite T W.words.fragment.H0 := Module.Finite.of_surjective
    (Ideal.Quotient.mkₐ T W.words.fragment.boundaries).toLinearMap
    (Ideal.Quotient.mkₐ_surjective T W.words.fragment.boundaries)
  exact (full_iff_window W Z φ (nodeThree W c T a roots residue)
    b₃ roots T residue cos).mpr (window_from_power W Z φ c G q)

#print axioms window_from_power
#print axioms from_power
end HigherReconstruction.PeifferBar.Adjoined

