import HigherReconstruction.D5GeoCompletedChartEndomorphism

/-! A true affine ring pullback over B identifies the two tensors used
for its chart endomorphisms. The given R-algebra equivalence must be of
the actual affine chart ring after base change, not a ring of formal
chartwise adic completions. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open scoped TensorProduct
universe u

private def actualTensorCongrFirst
    {R S D W : Type u} [CommRing R] [Ring S] [Ring D] [Ring W]
    [Algebra R S] [Algebra R D] [Algebra R W] (e : S ≃ₐ[R] D) :
    (S ⊗[R] W) ≃ₐ[R] (D ⊗[R] W) where
  toFun := Algebra.TensorProduct.map e.toAlgHom (AlgHom.id R W)
  invFun := Algebra.TensorProduct.map e.symm.toAlgHom (AlgHom.id R W)
  left_inv z := by
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul a w =>
      rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul]
      change e.symm (e a) ⊗ₜ[R] w = a ⊗ₜ[R] w
      rw [e.symm_apply_apply]
  right_inv z := by
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul a w =>
      rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul]
      change e (e.symm a) ⊗ₜ[R] w = a ⊗ₜ[R] w
      rw [e.apply_symm_apply]
  map_mul' := (Algebra.TensorProduct.map e.toAlgHom (AlgHom.id R W)).map_mul
  map_add' := (Algebra.TensorProduct.map e.toAlgHom (AlgHom.id R W)).map_add
  commutes' := (Algebra.TensorProduct.map e.toAlgHom (AlgHom.id R W)).commutes

variable {B A R D W : Type u} [CommRing B] [CommRing A] [CommRing R] [CommRing D] [Ring W]
variable [Algebra B A] [Algebra B R] [Algebra R D] [Algebra R W] [Algebra B W] [IsScalarTower B R W]

def actualTensorBaseInterchange (e : (R ⊗[B] A) ≃ₐ[R] D) :
    (A ⊗[B] W) ≃+* (D ⊗[R] W) :=
  (chartTensorRing (B:=B) A R W).trans (actualTensorCongrFirst (W:=W) e).toRingEquiv

theorem actualTensorBaseInterchange_tmul (e : (R ⊗[B] A) ≃ₐ[R] D) (a : A) (w : W) :
    actualTensorBaseInterchange e (a ⊗ₜ[B] w) = (e ((1 : R) ⊗ₜ[B] a)) ⊗ₜ[R] w := by
  change Algebra.TensorProduct.map e.toAlgHom (AlgHom.id R W) (((1 : R) ⊗ₜ[B] a) ⊗ₜ[R] w) = _
  rw [Algebra.TensorProduct.map_tmul] <;> rfl

#print axioms actualTensorBaseInterchange
#print axioms actualTensorBaseInterchange_tmul
end HigherReconstruction.D5ActualAffine
end
