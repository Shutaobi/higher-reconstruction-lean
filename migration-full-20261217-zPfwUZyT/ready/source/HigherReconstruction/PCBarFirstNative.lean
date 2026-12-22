import HigherReconstruction.PCBarFirstBalancedAll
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


def fillEquiv (q : ℕ) : OverR k R N M I q ≃ₗ[k] CompletedR k R N M I q :=
  ordinaryTwo k R N M I q ≪≫ₗ (completedTwo k R N M I q).symm

theorem fillEquiv_eq (q : ℕ) (z : OverR k R N M I q) :
    fillEquiv (I:=I) q z = fill k R N M I q z := by
  apply (completedTwo k R N M I q).injective
  change completedTwo k R N M I q ((completedTwo k R N M I q).symm
    (ordinaryTwo k R N M I q z)) = _
  rw [LinearEquiv.apply_symm_apply,on_ordinary]


def ordinaryAction (q : ℕ) : Module.End k (OverR k R N M I q) where
  toFun := (leftLimitR I f q).rTensor M
  map_add' := map_add _
  map_smul' c x := (map_smul ((leftLimitR I f q).rTensor M) (algebraMap k R c) x)

def balancedCompleted (q : ℕ) : Module.End k (CompletedR k R N M I q) :=
  (fillEquiv (I:=I) q).toLinearMap.comp ((ordinaryAction I f q).comp
    (fillEquiv (I:=I) q).symm.toLinearMap)

theorem rebalance_all (q : ℕ) (z : CompletedR k R N M I q) :
    completed I f q (rebalance k R N M I q z) =
      rebalance k R N M I q (balancedCompleted I f q z) := by
  obtain ⟨y,rfl⟩ := (fillEquiv (k:=k) (R:=R) (N:=N) (M:=M) (I:=I) q).surjective z
  have h : balancedCompleted I f q (fillEquiv (I:=I) q y) =
      fillEquiv (I:=I) q ((leftLimitR I f q).rTensor M y) := by
    change fillEquiv (I:=I) q (ordinaryAction I f q
      ((fillEquiv (I:=I) q).symm (fillEquiv (I:=I) q y))) = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  rw [h,fillEquiv_eq,fillEquiv_eq,rebalance_natural]

#print axioms fillEquiv_eq
#print axioms rebalance_all
end HigherReconstruction.PCTensor.Bar.First

