import D5ActualRelativeTensorCenter
import D5ActualCentralReadAlgebraUpgrade

/-! The exact arc tensor defines a central scalar even before identifying
the actual target section algebra. Thus the same action can be installed
on every original Čech face without an auxiliary candidate equivalence. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open scoped TensorProduct
universe u
variable {B A W D E E' : Type u}
variable [CommRing B] [CommRing A] [CommRing W] [CommRing D] [Ring E] [Ring E']
variable [Algebra B A] [Algebra B W] [Algebra B E] [Algebra A D]
variable (target : (A ⊗[B] W) ≃ₐ[A] D) (old : W →ₐ[B] E)
variable (central : ∀ w : W, ∀ e : E, old w * e = e * old w)

include central in
theorem nativeActualRelativeTensorCenter_central (d : D) (y : A ⊗[B] E) :
    nativeActualRelativeTensorCenter target old d * y = y * nativeActualRelativeTensorCenter target old d := by
  let L := Algebra.TensorProduct.map (AlgHom.id A A) old
  have pure (a : A) (r : W) (z : A ⊗[B] E) :
      ((a ⊗ₜ[B] old r) * z) = z * (a ⊗ₜ[B] old r) := by
    induction z using TensorProduct.induction_on with
    | zero => simp only [mul_zero, zero_mul]
    | add x z hx hz => rw [mul_add, add_mul, hx, hz]
    | tmul b e =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, central r e, mul_comm a b]
  have all (w : A ⊗[B] W) : L w * y = y * L w := by
    induction w using TensorProduct.induction_on with
    | zero => simp only [map_zero, mul_zero, zero_mul]
    | add x z hx hz => simp only [map_add, add_mul, mul_add, hx, hz]
    | tmul a r =>
        change Algebra.TensorProduct.map (AlgHom.id A A) old (a ⊗ₜ[B] r) * y =
          y * Algebra.TensorProduct.map (AlgHom.id A A) old (a ⊗ₜ[B] r)
        simpa only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply] using pure a r y
  exact all (target.symm d)

def nativeActualRelativeTensorSurfaceAlgebra : Algebra D (A ⊗[B] E) where
  toSMul := (nativeActualRelativeTensorCenter target old).toRingHom.toModule.toSMul
  algebraMap := (nativeActualRelativeTensorCenter target old).toRingHom
  commutes' := nativeActualRelativeTensorCenter_central target old central
  smul_def' _ _ := rfl

variable [Algebra D E']

theorem nativeActualRelativeTensorSurfaceAlgebra_matchesUpgrade
    (e : (A ⊗[B] E) ≃+* E')
    (h : ∀ d : D, e (nativeActualRelativeTensorCenter target old d) = algebraMap D E' d) :
    nativeActualRelativeTensorSurfaceAlgebra target old central =
      nativeActualAlgebraFromCentralRead e (nativeActualRelativeTensorCenter target old).toRingHom h := rfl

#print axioms nativeActualRelativeTensorCenter_central
#print axioms nativeActualRelativeTensorSurfaceAlgebra
#print axioms nativeActualRelativeTensorSurfaceAlgebra_matchesUpgrade
end HigherReconstruction.D5ActualAffine
end
