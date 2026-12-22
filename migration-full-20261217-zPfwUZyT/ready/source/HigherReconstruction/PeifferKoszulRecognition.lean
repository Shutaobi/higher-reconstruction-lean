import HigherReconstruction.PeifferKoszulGeometry
import HigherReconstruction.PeifferNodeRecognition
import HigherReconstruction.PeifferOmegaCriterion

/-! # Fixed-axis recognition via the directly computed sign matrix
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

variable (T : Type u) [CommRing T] [Algebra k T] [Algebra T Λ] [IsScalarTower k T Λ]
  [IsLocalRing T] [Module.Finite T Λ] [IsNoetherianRing T]
  [IsAdicComplete (maximalIdeal T) T]

include c q in
theorem from_sign [Nontrivial Λ] (a : Comparisons W) (ready : Ready W) (b₃ : COS.ThreeData (presentation Z))
  (roots : Block.RootCondition k)
  (residue : Function.Surjective (algebraMap k (T ⧸ maximalIdeal T)))
  (cos : COS.HasEnvelope a.transfer.M a.transfer.m) :
    fullOver W Z φ := by
  haveI : Module.Finite T W.words.fragment.H0 := Module.Finite.of_surjective
    (Ideal.Quotient.mkₐ T W.words.fragment.boundaries).toLinearMap
    (Ideal.Quotient.mkₐ_surjective T W.words.fragment.boundaries)
  obtain ⟨D,e⟩ := ready a cos
  exact (full_iff_window W Z φ D
    b₃ roots T residue e).mpr (window_from_power W Z φ c G q)

#print axioms from_sign
end HigherReconstruction.PeifferBar.Adjoined

