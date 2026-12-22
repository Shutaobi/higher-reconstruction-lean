import D5ActualRelativeTensorCenterAlgebra

/-! A restriction of the original section modules intertwining the
actual old wire scalars is linear over the genuine arc contraction
after tensoring. Additive signed faces need not be ring maps. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open scoped TensorProduct
universe u
variable {B A W D E E' : Type u}
variable [CommRing B] [CommRing A] [CommRing W] [CommRing D] [Ring E] [Ring E']
variable [Algebra B A] [Algebra B W] [Algebra B E] [Algebra B E'] [Algebra A D]
variable (target : (A ⊗[B] W) ≃ₐ[A] D) (old : W →ₐ[B] E) (old' : W →ₐ[B] E')
variable (f : E →ₗ[B] E')
variable (reads : ∀ (w : W) (x : E), f (old w * x) = old' w * f x)
variable (central : ∀ r : W, ∀ e : E, old r * e = e * old r)
variable (central' : ∀ r : W, ∀ e : E', old' r * e = e * old' r)

def nativeActualRelativeTensorSurfaceLinearFace :
    letI : Algebra D (A ⊗[B] E) := nativeActualRelativeTensorSurfaceAlgebra target old central
    letI : Algebra D (A ⊗[B] E') := nativeActualRelativeTensorSurfaceAlgebra target old' central'
    (A ⊗[B] E) →ₗ[D] (A ⊗[B] E') := by
  letI : Algebra D (A ⊗[B] E) := nativeActualRelativeTensorSurfaceAlgebra target old central
  letI : Algebra D (A ⊗[B] E') := nativeActualRelativeTensorSurfaceAlgebra target old' central'
  let fb := f.baseChange A
  let p := Algebra.TensorProduct.map (AlgHom.id A A) old
  let q := Algebra.TensorProduct.map (AlgHom.id A A) old'
  have compat (z : A ⊗[B] W) (x : A ⊗[B] E) :
      fb (p z * x) = q z * fb x := by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero, zero_mul]
    | add z z' hz hz' => simp only [map_add, add_mul, hz, hz']
    | tmul a r =>
      have hp : p (a ⊗ₜ[B] r) = a ⊗ₜ[B] old r := by
        simp only [p, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
      have hq : q (a ⊗ₜ[B] r) = a ⊗ₜ[B] old' r := by
        simp only [q, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
      rw [hp, hq]
      induction x using TensorProduct.induction_on with
      | zero => simp only [map_zero, mul_zero]
      | add x y hx hy => simp only [mul_add, map_add, hx, hy]
      | tmul b e =>
          simp only [fb, Algebra.TensorProduct.tmul_mul_tmul, LinearMap.baseChange_tmul, reads]
  exact { fb.toAddMonoidHom with
    map_smul' := fun d x => compat (target.symm d) x }

theorem nativeActualRelativeTensorSurfaceLinearFace_reads
    (z : A ⊗[B] E) :
    letI : Algebra D (A ⊗[B] E) := nativeActualRelativeTensorSurfaceAlgebra target old central
    letI : Algebra D (A ⊗[B] E') := nativeActualRelativeTensorSurfaceAlgebra target old' central'
    nativeActualRelativeTensorSurfaceLinearFace target old old' f reads central central' z = f.baseChange A z := rfl

#print axioms nativeActualRelativeTensorSurfaceLinearFace
#print axioms nativeActualRelativeTensorSurfaceLinearFace_reads
end HigherReconstruction.D5ActualAffine
end
