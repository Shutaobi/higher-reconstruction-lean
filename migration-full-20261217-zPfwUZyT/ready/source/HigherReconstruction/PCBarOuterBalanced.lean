import HigherReconstruction.PCBarOuterComparison
noncomputable section
namespace HigherReconstruction.PCTensor.Bar.Outer
open CompletedBarUnitInsertion CompletedBarUnitLimit CompletedBarAdicTower
open CompletedBarAdicProducts CompletedBarBirthLimit
open PCTensor.Faces
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
variable {k R N M : Type u} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup N] [Module k N] [Module R N] [IsScalarTower k R N]
    [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
    (I : Ideal R) (f : M →ₗ[R] M)

theorem stage_last (q n : ℕ) (x : Left k R N I (q+1) n) (m : M) :
    stageTwo (N:=N) I f q n (lastSlot k R N M I q n m x) =
      lastSlot k R N M I q n (f m) x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x r =>
    obtain ⟨a,rfl⟩ := ringMk_surj k R I n r
    rw [lastSlot_tmul,lastSlot_tmul]
    change _ ⊗ₜ[k] stageMap (k:=k) I f n (moduleMk k R M I n (a • m)) =
      _ ⊗ₜ[k] moduleMk k R M I n (a • f m)
    rw [stageMap_mk,map_smul f a m]
    rfl

variable [∀ i : ℕ, FiniteDimensional k (RingQuot R I i)]
  [∀ i : ℕ, FiniteDimensional k (ModuleQuot R N I i)] [IsAdicComplete I R]
  [IsAdicComplete I M] [Module.FinitePresentation R M]
attribute [local instance] lastModule scalarOrdinary scalarCompleted finiteLabels

theorem ordinary_balanced (q : ℕ) (x : OverR k R N M I q) :
    limit (N:=N) I f q (ordinaryTwo k R N M I q x) =
      ordinaryTwo k R N M I q (f.lTensor (Complete k R N I (q+1)) x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x m =>
    apply Subtype.ext
    funext n
    change stageTwo (N:=N) I f q n ((ordinaryTwo k R N M I q (x ⊗ₜ[R] m)).val n) =
      (ordinaryTwo k R N M I q (x ⊗ₜ[R] f m)).val n
    rw [ordinaryTwo_tmul,ordinaryTwo_tmul,stage_last]

theorem rebalance_natural (q : ℕ) (x : OverR k R N M I q) :
    completed (N:=N) I f q (rebalance k R N M I q (fill k R N M I q x)) =
      rebalance k R N M I q (fill k R N M I q (f.lTensor (Complete k R N I (q+1)) x)) := by
  have h (z : OverR k R N M I q) :
      twoEquiv k R N M I q (rebalance k R N M I q (fill k R N M I q z)) =
        ordinaryTwo k R N M I q z := by
    change twoEquiv k R N M I q ((twoEquiv k R N M I q).symm
      (completedTwo k R N M I q (fill k R N M I q z))) = _
    rw [LinearEquiv.apply_symm_apply,on_ordinary]
  apply (twoEquiv k R N M I q).injective
  change twoEquiv k R N M I q ((twoEquiv k R N M I q).symm
    (limit (N:=N) I f q (twoEquiv k R N M I q (rebalance k R N M I q (fill k R N M I q x))))) = _
  rw [LinearEquiv.apply_symm_apply,h,h,ordinary_balanced]

#print axioms ordinary_balanced
#print axioms rebalance_natural
end HigherReconstruction.PCTensor.Bar.Outer

