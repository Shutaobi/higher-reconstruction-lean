import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
import Mathlib.LinearAlgebra.CliffordAlgebra.Fold
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.Basic

/-! Exterior coordinate derivatives via a genuine square-zero matrix
lift; its upper off-diagonal entry is an odd antiderivation. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.ExteriorDiff

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

abbrev E (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V] := ExteriorAlgebra R V

def liftGen (f : V →ₗ[R] R) : V →ₗ[R] Matrix (Fin 2) (Fin 2) (E R V) where
  toFun x i j := if i = 0 then
    if j = 0 then -ExteriorAlgebra.ι R x else algebraMap R (E R V) (f x)
    else if j = 0 then 0 else ExteriorAlgebra.ι R x
  map_add' x y := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [add_comm]
  map_smul' a x := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Algebra.smul_def]

theorem liftGen_sq (f : V →ₗ[R] R) (x : V) : liftGen f x * liftGen f x = 0 := by
  have hc : Commute (algebraMap R (E R V) (f x)) (ExteriorAlgebra.ι R x) :=
    Algebra.commutes _ _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [liftGen,Matrix.mul_apply,Fin.sum_univ_two,hc.eq]

def rep (f : V →ₗ[R] R) : E R V →ₐ[R] Matrix (Fin 2) (Fin 2) (E R V) :=
  ExteriorAlgebra.lift R ⟨liftGen f,liftGen_sq f⟩

@[simp] theorem rep_gen (f : V →ₗ[R] R) (x : V) :
    rep f (ExteriorAlgebra.ι R x) = liftGen f x :=
  ExteriorAlgebra.lift_ι_apply _ _ _ _

def contract (f : V →ₗ[R] R) : E R V →ₗ[R] E R V where
  toFun x := rep f x 0 1
  map_add' x y := by simp
  map_smul' a x := by simp

theorem rep_bottom (f : V →ₗ[R] R) (x : E R V) :
    rep f x 1 0 = 0 ∧ rep f x 1 1 = x ∧ rep f x 0 0 = CliffordAlgebra.involute x := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    simp [AlgHom.commutes,Matrix.algebraMap_matrix_apply]
  | add x y hx hy =>
    simp [hx.1,hx.2.1,hx.2.2,hy.1,hy.2.1,hy.2.2]
  | ι_mul x v hx =>
    change rep f (ExteriorAlgebra.ι R v * x) 1 0 = 0 ∧
      rep f (ExteriorAlgebra.ι R v * x) 1 1 = ExteriorAlgebra.ι R v * x ∧
      rep f (ExteriorAlgebra.ι R v * x) 0 0 = CliffordAlgebra.involute (ExteriorAlgebra.ι R v * x)
    simp [Matrix.mul_apply,Fin.sum_univ_two,liftGen,hx.1,hx.2.1,hx.2.2,
      show CliffordAlgebra.involute (ExteriorAlgebra.ι R v) = -ExteriorAlgebra.ι R v
        from CliffordAlgebra.involute_ι _]

theorem contract_mul (f : V →ₗ[R] R) (x y : E R V) :
    contract f (x*y) = CliffordAlgebra.involute x * contract f y + contract f x * y := by
  change rep f (x*y) 0 1 = _
  rw [map_mul,Matrix.mul_apply,Fin.sum_univ_two,(rep_bottom f x).2.2,(rep_bottom f y).2.1]
  rfl

theorem contract_ι (f : V →ₗ[R] R) (x : V) :
    contract f (ExteriorAlgebra.ι R x) = algebraMap R (E R V) (f x) := by
  change rep f (ExteriorAlgebra.ι R x) 0 1 = _
  rw [rep_gen]
  rfl

theorem contract_scalar (f : V →ₗ[R] R) (a : R) :
    contract f (algebraMap R (E R V) a) = 0 := by
  change rep f (algebraMap R (E R V) a) 0 1 = _
  rw [AlgHom.commutes]
  simp [Matrix.algebraMap_matrix_apply]

#print axioms contract_mul
#print axioms contract_ι
#print axioms contract_scalar
end HigherReconstruction.ContactFormal.HKR.ExteriorDiff
