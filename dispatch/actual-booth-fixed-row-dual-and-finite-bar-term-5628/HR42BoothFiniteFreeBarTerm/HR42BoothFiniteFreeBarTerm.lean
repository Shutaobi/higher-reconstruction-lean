import HigherReconstruction.HR42BoothExactBarTermAction
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! When the term V in Booth's comparison is finite free, the
*same* natural evaluation map is an equivalence. The basis is used
only to prove bijectivity; the map itself retains its pairing read. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open PCTensor.Words
open scoped TensorProduct
universe u

private def boothLinearPiHom {R L I : Type u} [CommRing R] [AddCommGroup L] [Module R L] :
    (I → (L →ₗ[R] R)) ≃ₗ[R] (L →ₗ[R] (I → R)) where
  toFun f := LinearMap.pi f
  invFun f := fun i => (LinearMap.proj i).comp f
  left_inv f := funext (fun _ => LinearMap.ext (fun _ => rfl))
  right_inv f := LinearMap.ext (fun _ => funext (fun _ => rfl))
  map_add' _ _ := LinearMap.ext (fun _ => funext (fun _ => rfl))
  map_smul' _ _ := LinearMap.ext (fun _ => funext (fun _ => rfl))

private theorem boothLinearPiHom_apply {R L I : Type u} [CommRing R] [AddCommGroup L]
    [Module R L] (f : I → (L →ₗ[R] R)) (x : L) (i : I) :
    boothLinearPiHom f x i = f i x := rfl

variable {R G : Type u} [CommRing R] [AddCommGroup G] [Module R G]
    (k : Type u) [Field k] [Algebra k R] [Module k G] [IsScalarTower k R G]
    (E : Corner R G)
    (I : Type u) [Fintype I] [DecidableEq I]

def boothBarTermPiEquiv :
    (I → R) ⊗[R] M R (E.data k) ≃ₗ[R] (N R (E.data k) →ₗ[R] (I → R)) :=
  ((TensorProduct.comm R (I → R) (M R (E.data k))).trans
    (TensorProduct.piScalarRight R R (M R (E.data k)) I)).trans
    ((LinearEquiv.piCongrRight (fun _ : I => boothWordRowDual k E)).trans boothLinearPiHom)

theorem boothBarTermPiEquiv_tmul (v : I → R) (y : M R (E.data k))
    (x : N R (E.data k)) (i : I) :
    boothBarTermPiEquiv k E I (v ⊗ₜ[R] y) x i = v i * boothWordRowDual k E y x := by
  simp only [boothBarTermPiEquiv, LinearEquiv.trans_apply, TensorProduct.comm_tmul,
    TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul,
    boothLinearPiHom_apply, LinearEquiv.piCongrRight_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul]

variable {V : Type u} [AddCommGroup V] [Module R V] (b : V ≃ₗ[R] (I → R))

def boothBarFiniteTermEquiv :
    V ⊗[R] M R (E.data k) ≃ₗ[R] (N R (E.data k) →ₗ[R] V) :=
  ((TensorProduct.congr b (LinearEquiv.refl R (M R (E.data k)))).trans
    (boothBarTermPiEquiv k E I)).trans
    (LinearEquiv.arrowCongr (LinearEquiv.refl R (N R (E.data k))) b.symm)

theorem boothBarFiniteTermEquiv_tmul (v : V) (y : M R (E.data k)) (x : N R (E.data k)) :
    boothBarFiniteTermEquiv k E I b (v ⊗ₜ[R] y) x = (boothWordRowDual k E y x) • v := by
  apply b.injective
  funext i
  simp only [boothBarFiniteTermEquiv, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    LinearEquiv.refl_apply, LinearEquiv.arrowCongr_apply, LinearEquiv.refl_symm,
    LinearEquiv.apply_symm_apply, boothBarTermPiEquiv_tmul, map_smul, Pi.smul_apply, smul_eq_mul]
  exact mul_comm _ _

theorem boothBarFiniteTermEquiv_eq_action :
    (boothBarFiniteTermEquiv k E I b).toLinearMap = boothBarTermAction k E V := by
  apply TensorProduct.ext'
  intro v y
  apply LinearMap.ext
  intro x
  exact (boothBarFiniteTermEquiv_tmul k E I b v y x).trans
    (boothBarTermAction_tmul k E V v y x).symm

#print axioms boothBarTermPiEquiv_tmul
#print axioms boothBarFiniteTermEquiv_eq_action
end HigherReconstruction.FiniteQuotient.Recognition
end
