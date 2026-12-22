import Mathlib.Algebra.Module.LinearMap.Basic

/-! Negate the values of a linear map using the fixed scalar actions,
without inferring an additive-group instance on the space of maps. -/
namespace HigherReconstruction.Characteristic.Envelope

universe u v w
variable {R : Type u} [Semiring R] {A : Type v} [AddCommMonoid A] [Module R A]
  {B : Type w} [AddCommGroup B] [Module R B]

def pointwiseLinearNeg31 (f : A →ₗ[R] B) : A →ₗ[R] B where
  toFun x := -(f x)
  map_add' x y :=
    (congrArg (fun z : B => -z) (map_add f x y)).trans (neg_add (f x) (f y))
  map_smul' a x :=
    (congrArg (fun z : B => -z) (map_smul f a x)).trans (smul_neg a (f x)).symm

theorem pointwiseLinearNeg_apply31 (f : A →ₗ[R] B) (x : A) :
    pointwiseLinearNeg31 f x = -(f x) := rfl

#print axioms pointwiseLinearNeg31
#print axioms pointwiseLinearNeg_apply31
end HigherReconstruction.Characteristic.Envelope
