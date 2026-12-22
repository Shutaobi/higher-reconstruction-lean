import HigherReconstruction.PCBarFirstBalance
noncomputable section
namespace HigherReconstruction.PCTensor.Bar.First
open CompletedBarUnitInsertion CompletedBarUnitLimit CompletedBarAdicTower
open CompletedBarAdicProducts CompletedBarBirthLimit
open PCTensor.Faces
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000
variable {k R N M : Type u} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup N] [Module k N] [Module R N] [IsScalarTower k R N]
    [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]

variable (I : Ideal R) (f : Module.End R N)
variable [∀ i : ℕ, FiniteDimensional k (RingQuot R I i)]
  [∀ i : ℕ, FiniteDimensional k (ModuleQuot R N I i)] [IsAdicComplete I R]
  [IsAdicComplete I M] [Module.FinitePresentation R M]
attribute [local instance] lastModule scalarOrdinary scalarCompleted finiteLabels

def leftLimitR (q : ℕ) : Module.End R (Complete k R N I (q+1)) where
  toFun := leftLimit I f (q+1)
  map_add' := map_add _
  map_smul' r x := by
    apply Subtype.ext; funext n
    change stage I f (q+1) n ((r • x).val n) = (r • leftLimit I f (q+1) x).val n
    rw [smul_level,smul_level,rightAct_as_mul,rightAct_as_mul]
    let t := x.val n
    change stage I f (q+1) n ((LinearMap.mulRight k (ringMk k R I n r)).lTensor _ t) =
      (LinearMap.mulRight k (ringMk k R I n r)).lTensor _ (stage I f (q+1) n t)
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul x y => rfl

omit [∀ i : ℕ, FiniteDimensional k (RingQuot R I i)]
  [∀ i : ℕ, FiniteDimensional k (ModuleQuot R N I i)] [IsAdicComplete I R]
  [IsAdicComplete I M] [Module.FinitePresentation R M] in
theorem lastSlot_natural (q n : ℕ) (y : M) (z : Left k R N I (q+1) n) :
    stageTwo I f q n (lastSlot k R N M I q n y z) =
      lastSlot k R N M I q n y (stage I f (q+1) n z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x a =>
    obtain ⟨r,rfl⟩ := ringMk_surj k R I n a
    change stageTwo I f q n (lastSlot k R N M I q n y (x ⊗ₜ[k] ringMk k R I n r)) =
      lastSlot k R N M I q n y (stage I f q n x ⊗ₜ[k] ringMk k R I n r)
    rw [lastSlot_tmul,lastSlot_tmul]
    rfl

theorem ordinary_balanced (q : ℕ) (z : OverR k R N M I q) :
    limit I f q (ordinaryTwo k R N M I q z) =
      ordinaryTwo k R N M I q ((leftLimitR I f q).rTensor M z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y =>
    apply Subtype.ext; funext n
    change stageTwo I f q n ((ordinaryTwo k R N M I q (x ⊗ₜ[R] y)).val n) =
      (ordinaryTwo k R N M I q (leftLimit I f (q+1) x ⊗ₜ[R] y)).val n
    rw [ordinaryTwo_tmul,ordinaryTwo_tmul]
    exact lastSlot_natural I f q n y (x.val n)

theorem rebalance_natural (q : ℕ) (z : OverR k R N M I q) :
    completed I f q (rebalance k R N M I q (fill k R N M I q z)) =
      rebalance k R N M I q (fill k R N M I q ((leftLimitR I f q).rTensor M z)) := by
  have h (x : OverR k R N M I q) :
      twoEquiv k R N M I q (rebalance k R N M I q (fill k R N M I q x)) =
        ordinaryTwo k R N M I q x := by
    change twoEquiv k R N M I q ((twoEquiv k R N M I q).symm
      (completedTwo k R N M I q (fill k R N M I q x))) = _
    rw [LinearEquiv.apply_symm_apply,on_ordinary]
  apply (twoEquiv k R N M I q).injective
  rw [h]
  change twoEquiv k R N M I q ((twoEquiv k R N M I q).symm
    (limit I f q (twoEquiv k R N M I q (rebalance k R N M I q (fill k R N M I q z))))) = _
  rw [LinearEquiv.apply_symm_apply,h,ordinary_balanced]

#print axioms leftLimitR
#print axioms ordinary_balanced
#print axioms rebalance_natural
end HigherReconstruction.PCTensor.Bar.First

