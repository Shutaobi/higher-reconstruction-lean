import HigherReconstruction.PCBarFirstNative
noncomputable section
namespace HigherReconstruction.PCTensor.Bar.First
open CompletedBarUnitInsertion CompletedBarUnitLimit CompletedBarAdicTower
open CompletedBarAdicProducts CompletedBarBirthLimit
open PCTensor.Faces
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 2200000
set_option maxRecDepth 1600
set_option synthInstance.maxHeartbeats 220000
variable {k R N M : Type u} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup N] [Module k N] [Module R N] [IsScalarTower k R N]
    [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]

variable (I : Ideal R) (f : Module.End R N)
variable [∀ i : ℕ, FiniteDimensional k (RingQuot R I i)]
  [∀ i : ℕ, FiniteDimensional k (ModuleQuot R N I i)] [IsAdicComplete I R]
  [IsAdicComplete I M] [Module.FinitePresentation R M]
attribute [local instance] lastModule scalarOrdinary scalarCompleted finiteLabels



variable (g : Module.End R M)

def rightOver (q : ℕ) : Module.End k (OverR k R N M I q) where
  toFun := g.lTensor (Complete k R N I (q+1))
  map_add' := map_add _
  map_smul' c x := map_smul (g.lTensor (Complete k R N I (q+1))) (algebraMap k R c) x

def rightBalancedCompleted (q : ℕ) : Module.End k (CompletedR k R N M I q) :=
  (fillEquiv (I:=I) q).toLinearMap.comp ((rightOver I g q).comp
    (fillEquiv (I:=I) q).symm.toLinearMap)

theorem rebalance_right (q : ℕ) (z : CompletedR k R N M I q) :
    Outer.completed I g q (rebalance k R N M I q z) =
      rebalance k R N M I q (rightBalancedCompleted I g q z) := by
  obtain ⟨y,rfl⟩ := (fillEquiv (k:=k) (R:=R) (N:=N) (M:=M) (I:=I) q).surjective z
  have h : rightBalancedCompleted I g q (fillEquiv (I:=I) q y) =
      fillEquiv (I:=I) q (g.lTensor (Complete k R N I (q+1)) y) := by
    change fillEquiv (I:=I) q (rightOver I g q
      ((fillEquiv (I:=I) q).symm (fillEquiv (I:=I) q y))) = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  rw [h,fillEquiv_eq,fillEquiv_eq,Outer.rebalance_natural]

theorem native_commute (q : ℕ) (z : CompletedR k R N M I q) :
    balancedCompleted I f q (rightBalancedCompleted I g q z) =
      rightBalancedCompleted I g q (balancedCompleted I f q z) := by
  apply (rebalance k R N M I q).injective
  rw [← rebalance_all,← rebalance_right,← rebalance_right,← rebalance_all]
  exact commute I f g q _

#print axioms rebalance_right
#print axioms native_commute
end HigherReconstruction.PCTensor.Bar.First

