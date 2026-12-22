import D5ActualRelativeTensorCenterAlgebra

/-! A genuine restriction of old section algebras remains a
restriction over the actual contraction Surface after the arc.
The arbitrary base tensor induces the same underlying map. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open scoped TensorProduct
universe u
variable {B A W D E E' : Type u}
variable [CommRing B] [CommRing A] [CommRing W] [CommRing D] [Ring E] [Ring E']
variable [Algebra B A] [Algebra B W] [Algebra B E] [Algebra B E'] [Algebra A D]
variable (target : (A ⊗[B] W) ≃ₐ[A] D) (old : W →ₐ[B] E) (old' : W →ₐ[B] E')
variable (f : E →ₐ[B] E') (reads : f.comp old = old')

include reads in
theorem nativeActualRelativeTensorCenter_map
    (d : D) :
    Algebra.TensorProduct.map (AlgHom.id A A) f (nativeActualRelativeTensorCenter target old d) =
      nativeActualRelativeTensorCenter target old' d := by
  let fA := Algebra.TensorProduct.map (AlgHom.id A A) f
  let u := Algebra.TensorProduct.map (AlgHom.id A A) old
  let v := Algebra.TensorProduct.map (AlgHom.id A A) old'
  change fA (u (target.symm d)) = v (target.symm d)
  suffices h : ∀ z : A ⊗[B] W, fA (u z) = v z from h (target.symm d)
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a r =>
      have h : f (old r) = old' r := DFunLike.congr_fun reads r
      simp only [fA, u, v, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, h]

variable (central : ∀ r : W, ∀ e : E, old r * e = e * old r)
variable (central' : ∀ r : W, ∀ e : E', old' r * e = e * old' r)

def nativeActualRelativeTensorSurfaceFace :
    letI : Algebra D (A ⊗[B] E) := nativeActualRelativeTensorSurfaceAlgebra target old central
    letI : Algebra D (A ⊗[B] E') := nativeActualRelativeTensorSurfaceAlgebra target old' central'
    (A ⊗[B] E) →ₐ[D] (A ⊗[B] E') := by
  letI : Algebra D (A ⊗[B] E) := nativeActualRelativeTensorSurfaceAlgebra target old central
  letI : Algebra D (A ⊗[B] E') := nativeActualRelativeTensorSurfaceAlgebra target old' central'
  exact { (Algebra.TensorProduct.map (AlgHom.id A A) f).toRingHom with
    commutes' := nativeActualRelativeTensorCenter_map target old old' f reads }

theorem nativeActualRelativeTensorSurfaceFace_reads
    (z : A ⊗[B] E) :
    letI : Algebra D (A ⊗[B] E) := nativeActualRelativeTensorSurfaceAlgebra target old central
    letI : Algebra D (A ⊗[B] E') := nativeActualRelativeTensorSurfaceAlgebra target old' central'
    nativeActualRelativeTensorSurfaceFace target old old' f reads central central' z =
      Algebra.TensorProduct.map (AlgHom.id A A) f z := rfl

#print axioms nativeActualRelativeTensorCenter_map
#print axioms nativeActualRelativeTensorSurfaceFace
#print axioms nativeActualRelativeTensorSurfaceFace_reads
end HigherReconstruction.D5ActualAffine
end
