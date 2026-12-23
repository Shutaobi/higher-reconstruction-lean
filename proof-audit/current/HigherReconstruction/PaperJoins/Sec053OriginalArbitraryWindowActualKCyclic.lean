import HigherReconstruction.PaperJoins.Sec053OriginalArbitraryMarkedFirstWindowOddClass
import HigherReconstruction.PaperJoins.Sec053SignedWindowCriterion

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.MinimalIngress
open BarTriangular BarVariation HHBarMap HHArityCone HHPrimitive
open HHBarMap.DGSide PeifferLinear PeifferBridge TwoTerm
open ResidueDual ResidueDual.Series
attribute [local instance] Series.isLocal Series.isNoetherian
universe u

variable {k Λ D : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    [Ring D] [Algebra k D] [Algebra (O k) D] [IsScalarTower k (O k) D]
    (W : HAdjoin.Data k Λ) [Nontrivial W.words.fragment.H0]
    (P : ResidueDual.Parameter k W.words.fragment.H0 D)
    {B : Chart k W.words.fragment.H0 (Omega k D)}
    {m : P.actions.cycles} {s : (balanced W).Choice}
    (p : Coefficients (balanced W) s P.actions)
    (t : Transition (source B P.actions m) (Kernel.qModel (balanced W)))

/-- The ordinary central cyclic submodule of this first-window model, using
its own read in the original window. The Peiffer section may be chosen anew. -/
theorem originalFirstWindowCanonicalCyclic_of_actualH53
    (read : ∀ b : Omega k D, (wordsEdge W).equiv ((-2:ℤ)+1)
      (Fixed.oddClass (Kernel.algebra (balanced W)) t b) =
        windowHminus W (p.e.symm b)) (c : (balanced W).Choice) :
    P.canonicalCyclic m = P.canonicalCyclic (-(p.cycle c)) := by
  have hk : P.actions.kappa m = -P.actions.kappa (p.cycle c) :=
    originalFirstWindowKappa_of_actualH53 W p t read c
  unfold ResidueDual.Parameter.canonicalCyclic
  apply congrArg (FixedPhi.cyclic (Subring.center D))
  apply (FixedPhi.Ordinary.three P.actions).injective
  change P.actions.kappa m = P.actions.kappa (-(p.cycle c))
  exact hk.trans (map_neg P.actions.boundaries.mkQ (p.cycle c)).symm

#print axioms originalFirstWindowCanonicalCyclic_of_actualH53
end HigherReconstruction.PeifferBar.Adjoined.MinimalIngress
end
