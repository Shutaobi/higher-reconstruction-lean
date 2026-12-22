import HigherReconstruction.DiagonalFieldTensorCochain31

/-! The actual mapping cone commutes with tensoring on the left,
degree by degree. This is a proof with the two literal projections
and inclusions, not a tensor-exactness postulate. -/
noncomputable section
namespace HigherReconstruction.DiagonalEnriched.FieldLeftTensor31
open scoped TensorProduct
open DiagonalTower (Cochain Chain Quasi)
open DiagonalTriangle (mappingCone)
universe u
variable {k : Type u} [Field k]
variable (W : Type u) [AddCommGroup W] [Module k W]
variable {C D : Cochain.{u,u} k} (f : Chain C D)

def leftTensorConeSplit31 (q : ℤ) :
    (leftTensorCochain31 W (mappingCone f)).X q →ₗ[k] (mappingCone (leftTensorChain31 W f)).X q :=
  (LinearMap.lTensor W (LinearMap.fst k (D.X q) (C.X (q+1)))).prod
    (LinearMap.lTensor W (LinearMap.snd k (D.X q) (C.X (q+1))))

def leftTensorConeJoin31 (q : ℤ) :
    (mappingCone (leftTensorChain31 W f)).X q →ₗ[k] (leftTensorCochain31 W (mappingCone f)).X q :=
  ((LinearMap.lTensor W (LinearMap.inl k (D.X q) (C.X (q+1)))).comp
    (LinearMap.fst k (W ⊗ₜ[k] D.X q) (W ⊗ₜ[k] C.X (q+1)))) +
  ((LinearMap.lTensor W (LinearMap.inr k (D.X q) (C.X (q+1)))).comp
    (LinearMap.snd k (W ⊗ₜ[k] D.X q) (W ⊗ₜ[k] C.X (q+1))))

theorem leftTensorConeSplit_tmul31 (q : ℤ) (w : W) (a : D.X q) (b : C.X (q+1)) :
    leftTensorConeSplit31 W f q (w ⊗ₜ[k] (a,b)) =
      (w ⊗ₜ[k] a,w ⊗ₜ[k] b) := rfl

private theorem leftTensorCone_join_split31 (q : ℤ) (x : (leftTensorCochain31 W (mappingCone f)).X q) :
    leftTensorConeJoin31 W f q (leftTensorConeSplit31 W f q x) = x := by
  refine TensorProduct.induction_on x ?_ ?_ ?_
  · rw [map_zero,map_zero]
  · rintro w ⟨a,b⟩
    rw [leftTensorConeSplit_tmul31]
    change w ⊗ₜ[k] (a,(0:C.X (q+1))) + w ⊗ₜ[k] ((0:D.X q),b) = w ⊗ₜ[k] (a,b)
    rw [← TensorProduct.tmul_add]
    exact congrArg (fun z : D.X q × C.X (q+1) => w ⊗ₜ[k] z)
      (Prod.ext (add_zero a) (zero_add b))
  · intro x y hx hy
    simp only [map_add,hx,hy]

private theorem leftTensorCone_split_inl31 (q : ℤ) (x : W ⊗ₜ[k] D.X q) :
    leftTensorConeSplit31 W f q (LinearMap.lTensor W (LinearMap.inl k (D.X q) (C.X (q+1))) x) =
      (x,0) := by
  refine TensorProduct.induction_on x ?_ ?_ ?_
  · rw [map_zero,map_zero]
    rfl
  · intro w a
    change leftTensorConeSplit31 W f q (w ⊗ₜ[k] (a,0)) = (w ⊗ₜ[k] a,0)
    rw [leftTensorConeSplit_tmul31,TensorProduct.tmul_zero]
  · intro x y hx hy
    rw [map_add,map_add,hx,hy]
    exact Prod.ext rfl (zero_add _)

private theorem leftTensorCone_split_inr31 (q : ℤ) (x : W ⊗ₜ[k] C.X (q+1)) :
    leftTensorConeSplit31 W f q (LinearMap.lTensor W (LinearMap.inr k (D.X q) (C.X (q+1))) x) =
      (0,x) := by
  refine TensorProduct.induction_on x ?_ ?_ ?_
  · rw [map_zero,map_zero]
    rfl
  · intro w b
    change leftTensorConeSplit31 W f q (w ⊗ₜ[k] (0,b)) = (0,w ⊗ₜ[k] b)
    rw [leftTensorConeSplit_tmul31,TensorProduct.tmul_zero]
  · intro x y hx hy
    rw [map_add,map_add,hx,hy]
    exact Prod.ext (zero_add _) rfl

theorem leftTensorConeSplit_bij31 (q : ℤ) :
    Function.Bijective (leftTensorConeSplit31 W f q) := by
  constructor
  · intro x y h
    exact (leftTensorCone_join_split31 W f q x).symm.trans
      ((congrArg (leftTensorConeJoin31 W f q) h).trans (leftTensorCone_join_split31 W f q y))
  · rintro ⟨x,y⟩
    refine ⟨leftTensorConeJoin31 W f q (x,y),?_⟩
    change leftTensorConeSplit31 W f q
      (LinearMap.lTensor W (LinearMap.inl k (D.X q) (C.X (q+1))) x +
       LinearMap.lTensor W (LinearMap.inr k (D.X q) (C.X (q+1))) y) = (x,y)
    rw [map_add,leftTensorCone_split_inl31,leftTensorCone_split_inr31]
    exact Prod.ext (add_zero _) (zero_add _)

def leftTensorConeSplitChain31 :
    Chain (leftTensorCochain31 W (mappingCone f)) (mappingCone (leftTensorChain31 W f)) where
  app := leftTensorConeSplit31 W f
  comm q x := by
    refine TensorProduct.induction_on x ?_ ?_ ?_
    · rw [map_zero,map_zero,map_zero,map_zero]
    · rintro w ⟨a,b⟩
      rw [leftTensorConeSplit_tmul31]
      change (w ⊗ₜ[k] D.d q a + w ⊗ₜ[k] f.app (q+1) b, -(w ⊗ₜ[k] C.d (q+1) b)) =
        leftTensorConeSplit31 W f (q+1) (w ⊗ₜ[k] (D.d q a + f.app (q+1) b,-C.d (q+1) b))
      rw [leftTensorConeSplit_tmul31,TensorProduct.tmul_add,TensorProduct.tmul_neg]
    · intro x y hx hy
      simp only [map_add,hx,hy]

theorem leftTensorChain_quasi31 (hf : Quasi f) : Quasi (leftTensorChain31 W f) := by
  apply quasi_of_acyclic
  intro q z hz
  obtain ⟨x,rfl⟩ := (leftTensorConeSplit_bij31 W f (q+1)).surjective z
  let J := leftTensorConeSplitChain31 W f
  have hx : (leftTensorCochain31 W (mappingCone f)).d (q+1) x = 0 := by
    apply (leftTensorConeSplit_bij31 W f (q+1+1)).injective
    rw [map_zero]
    exact (J.comm (q+1) x).symm.trans hz
  obtain ⟨y,hy⟩ := leftTensor_acyclic31 W (mappingCone f) (acyclic_cone f hf) q x hx
  exact ⟨J.app q y,(J.comm q y).trans (congrArg (J.app (q+1)) hy)⟩

#print axioms leftTensorConeSplit_bij31
#print axioms leftTensorConeSplitChain31
#print axioms leftTensorChain_quasi31
end HigherReconstruction.DiagonalEnriched.FieldLeftTensor31
end
