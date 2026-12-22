import HigherReconstruction.DiagonalFieldTensorConeQuasi31

/-! Reflect a quasi-isomorphism of a specified native cochain arrow
when the tensor coefficient has an evaluation taking value one.
The same mapped cone and its original tensor comparison are used. -/
noncomputable section
namespace HigherReconstruction.DiagonalEnriched.FieldLeftTensor31
open scoped TensorProduct
open DiagonalTower (Cochain Chain Quasi)
open DiagonalTriangle (mappingCone)
universe u
variable {k : Type u} [Field k] (W : Type u) [AddCommGroup W] [Module k W]

def leftTensorProject31 (ell : W →ₗ[k] k) (C : Cochain.{u,u} k) (n : ℤ) :
    (leftTensorCochain31 W C).X n →ₗ[k] C.X n :=
  (TensorProduct.lid k (C.X n)).toLinearMap.comp (ell.rTensor (C.X n))

theorem leftTensorProject_tmul31 (ell : W →ₗ[k] k) (C : Cochain.{u,u} k)
    (n : ℤ) (w : W) (x : C.X n) : leftTensorProject31 W ell C n (w ⊗ₜ[k] x) = ell w • x := by
  simp only [leftTensorProject31,LinearMap.comp_apply,LinearMap.rTensor_tmul,
    LinearEquiv.coe_coe,TensorProduct.lid_tmul]

def leftTensorProjectChain31 (ell : W →ₗ[k] k) (C : Cochain.{u,u} k) :
    Chain (leftTensorCochain31 W C) C where
  app := leftTensorProject31 W ell C
  comm n z := by
    refine TensorProduct.induction_on z ?_ ?_ ?_
    · rw [map_zero,map_zero,map_zero,map_zero]
    · intro w x
      change C.d n (leftTensorProject31 W ell C n (w ⊗ₜ[k] x)) =
        leftTensorProject31 W ell C (n+1) (w ⊗ₜ[k] C.d n x)
      rw [leftTensorProject_tmul31,leftTensorProject_tmul31,map_smul]
    · intro x y hx hy
      simp only [map_add,hx,hy]

theorem leftTensor_acyclic_reflect_of_split31 (ell : W →ₗ[k] k) (w : W) (hw : ell w = 1)
    (C : Cochain.{u,u} k) (h : Acyclic (leftTensorCochain31 W C)) : Acyclic C := by
  intro n y hy
  have hwy : (leftTensorCochain31 W C).d (n+1) (w ⊗ₜ[k] y) = 0 := by
    change w ⊗ₜ[k] C.d (n+1) y = 0
    rw [hy,TensorProduct.tmul_zero]
  obtain ⟨z,hz⟩ := h n (w ⊗ₜ[k] y) hwy
  let P := leftTensorProjectChain31 W ell C
  refine ⟨P.app n z,(P.comm n z).trans ?_⟩
  exact (congrArg (P.app (n+1)) hz).trans (by
    change leftTensorProject31 W ell C (n+1) (w ⊗ₜ[k] y) = y
    rw [leftTensorProject_tmul31,hw,one_smul])

theorem leftTensorChain_quasi_reflect_of_split31 {C D : Cochain.{u,u} k} (f : Chain C D)
    (ell : W →ₗ[k] k) (w : W) (hw : ell w = 1)
    (h : Quasi (leftTensorChain31 W f)) : Quasi f := by
  refine quasi_of_acyclic f (leftTensor_acyclic_reflect_of_split31 W ell w hw (mappingCone f) ?_)
  let J := leftTensorConeSplitChain31 W f
  intro n x hx
  have hy : (mappingCone (leftTensorChain31 W f)).d (n+1) (J.app (n+1) x) = 0 :=
    (J.comm (n+1) x).trans
      ((congrArg (J.app (n+1+1)) hx).trans (map_zero _))
  obtain ⟨y,hy'⟩ := (acyclic_cone (leftTensorChain31 W f) h) n (J.app (n+1) x) hy
  obtain ⟨z,hz⟩ := (leftTensorConeSplit_bij31 W f n).surjective y
  have hz' : J.app n z = y := hz
  refine ⟨z,(leftTensorConeSplit_bij31 W f (n+1)).injective ?_⟩
  change J.app (n+1) ((leftTensorCochain31 W (mappingCone f)).d n z) = J.app (n+1) x
  exact ((J.comm n z).symm.trans (congrArg ((mappingCone (leftTensorChain31 W f)).d n) hz')).trans hy'

theorem leftTensorChain_quasi_iff_of_split31 {C D : Cochain.{u,u} k} (f : Chain C D)
    (ell : W →ₗ[k] k) (w : W) (hw : ell w = 1) :
    Quasi (leftTensorChain31 W f) ↔ Quasi f :=
  ⟨leftTensorChain_quasi_reflect_of_split31 W f ell w hw,leftTensorChain_quasi31 W f⟩

#print axioms leftTensorProject_tmul31
#print axioms leftTensorProjectChain31
#print axioms leftTensor_acyclic_reflect_of_split31
#print axioms leftTensorChain_quasi_reflect_of_split31
#print axioms leftTensorChain_quasi_iff_of_split31
end HigherReconstruction.DiagonalEnriched.FieldLeftTensor31
end
