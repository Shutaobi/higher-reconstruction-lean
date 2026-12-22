import HigherReconstruction.DiagonalFieldAcyclicContract31

/-! Tensor on the left by a k-vector space in degree zero.
Everything is done on the original component tensor products. -/
noncomputable section
namespace HigherReconstruction.DiagonalEnriched.FieldLeftTensor31
open scoped TensorProduct
open DiagonalTower (Cochain Chain)
universe u
variable {k : Type u} [Field k]
variable (W : Type u) [AddCommGroup W] [Module k W]
variable {C D : Cochain.{u,u} k}

def leftTensorCochain31 (C : Cochain.{u,u} k) : Cochain.{u,u} k where
  X q := W ⊗[k] C.X q
  d q := LinearMap.lTensor W (C.d q)
  dd q x := by
    refine TensorProduct.induction_on x ?_ ?_ ?_
    · rw [map_zero,map_zero]
    · intro w z
      change w ⊗ₜ[k] C.d (q+1) (C.d q z) = 0
      rw [C.dd,TensorProduct.tmul_zero]
    · intro x y hx hy
      rw [map_add,map_add,hx,hy,zero_add]

def leftTensorChain31 (f : Chain C D) : Chain (leftTensorCochain31 W C) (leftTensorCochain31 W D) where
  app q := LinearMap.lTensor W (f.app q)
  comm q x := by
    refine TensorProduct.induction_on x ?_ ?_ ?_
    · rw [map_zero,map_zero,map_zero,map_zero]
    · intro w z
      change w ⊗ₜ[k] D.d q (f.app q z) = w ⊗ₜ[k] f.app (q+1) (C.d q z)
      rw [f.comm]
    · intro x y hx hy
      simp only [map_add,hx,hy]

private theorem leftTensor_contraction31 (C : Cochain.{u,u} k) (h : Acyclic C) (q : ℤ)
    (x : W ⊗[k] C.X (q+1)) :
    LinearMap.lTensor W (C.d q) (LinearMap.lTensor W (fieldAcyclicContract31 C q) x) +
      LinearMap.lTensor W (fieldAcyclicContract31 C (q+1)) (LinearMap.lTensor W (C.d (q+1)) x) = x := by
  refine TensorProduct.induction_on x ?_ ?_ ?_
  · rw [map_zero,map_zero,map_zero,map_zero,zero_add]
  · intro w z
    change w ⊗ₜ[k] C.d q (fieldAcyclicContract31 C q z) +
        w ⊗ₜ[k] fieldAcyclicContract31 C (q+1) (C.d (q+1) z) = w ⊗ₜ[k] z
    rw [← TensorProduct.tmul_add,fieldAcyclicContract31_app C h]
  · intro x y hx hy
    simp only [map_add]
    rw [add_add_add_comm,hx,hy]

theorem leftTensor_acyclic31 (C : Cochain.{u,u} k) (h : Acyclic C) :
    Acyclic (leftTensorCochain31 W C) := by
  intro q x hx
  refine ⟨LinearMap.lTensor W (fieldAcyclicContract31 C q) x, ?_⟩
  have hh := leftTensor_contraction31 W C h q x
  have hx' : LinearMap.lTensor W (C.d (q+1)) x = 0 := hx
  rw [hx',map_zero,add_zero] at hh
  exact hh

#print axioms leftTensorCochain31
#print axioms leftTensorChain31
#print axioms leftTensor_acyclic31
end HigherReconstruction.DiagonalEnriched.FieldLeftTensor31
end
