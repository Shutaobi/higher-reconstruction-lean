import HigherReconstruction.ExteriorSplit
import Mathlib.LinearAlgebra.Pi

/-!
# Exterior algebra under a linear change of coordinates

Conjugation transfers actual creation and contraction operators,
not merely their symbols. These lemmas support finite-rank induction.
-/

namespace HigherReconstruction.ExteriorCoordinates

open CompletedDiagonalOperators

noncomputable section

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]

def exteriorCongr (e : V ≃ₗ[R] W) : Ext R V ≃ₐ[R] Ext R W :=
  AlgEquiv.ofAlgHom (ExteriorAlgebra.map e.toLinearMap)
    (ExteriorAlgebra.map e.symm.toLinearMap)
    (by rw [ExteriorAlgebra.map_comp_map]; convert ExteriorAlgebra.map_id; ext x; simp)
    (by rw [ExteriorAlgebra.map_comp_map]; convert ExteriorAlgebra.map_id; ext x; simp)

@[simp] theorem exteriorCongr_creation (e : V ≃ₗ[R] W) (v : V) :
    exteriorCongr e (ExteriorAlgebra.ι R v) = ExteriorAlgebra.ι R (e v) :=
  ExteriorAlgebra.map_apply_ι e.toLinearMap v

theorem exteriorCongr_contract (e : V ≃ₗ[R] W) (f : Module.Dual R V) (x : Ext R V) :
    contract (f.comp e.symm.toLinearMap) (exteriorCongr e x) =
      exteriorCongr e (contract f x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    simp only [AlgEquiv.commutes, CliffordAlgebra.contractLeft_algebraMap, map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | ι_mul x v hx =>
    change contract (f.comp e.symm.toLinearMap) (exteriorCongr e (ExteriorAlgebra.ι R v * x)) =
      exteriorCongr e (contract f (ExteriorAlgebra.ι R v * x))
    simp only [map_mul, exteriorCongr_creation, CliffordAlgebra.contractLeft_ι_mul, hx,
      LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      map_sub, map_smul]

def operatorCongr (e : V ≃ₗ[R] W) : Ops R V ≃ₐ[R] Ops R W :=
  AlgEquiv.ofRingEquiv (f := (exteriorCongr e).toLinearEquiv.conjRingEquiv) (by
    intro r
    apply LinearMap.ext
    intro x
    change exteriorCongr e (scalar r ((exteriorCongr e).symm x)) = scalar r x
    rw [scalar_apply, scalar_apply, map_smul, AlgEquiv.apply_symm_apply])

@[simp] theorem operatorCongr_apply (e : V ≃ₗ[R] W) (f : Ops R V) (x : Ext R W) :
    operatorCongr e f x = exteriorCongr e (f ((exteriorCongr e).symm x)) := rfl

@[simp] theorem operatorCongr_wedge (e : V ≃ₗ[R] W) (v : V) :
    operatorCongr e (wedge v) = wedge (e v) := by
  apply LinearMap.ext
  intro x
  simp only [operatorCongr_apply, wedge_apply, map_mul, exteriorCongr_creation,
    AlgEquiv.apply_symm_apply]

@[simp] theorem operatorCongr_contract (e : V ≃ₗ[R] W) (f : Module.Dual R V) :
    operatorCongr e (contract f) = contract (f.comp e.symm.toLinearMap) := by
  apply LinearMap.ext
  intro x
  rw [operatorCongr_apply, ← exteriorCongr_contract, AlgEquiv.apply_symm_apply]

section Zero

variable (R V) [Subsingleton V]

def exteriorZero : Ext R V ≃ₐ[R] R :=
  AlgEquiv.ofAlgHom ExteriorAlgebra.algebraMapInv (Algebra.ofId R (Ext R V))
    (by ext)
    (by
      ext v
      rw [Subsingleton.elim v 0]
      simp)

theorem exterior_eq_smul_one (x : Ext R V) : x = exteriorZero R V x • 1 := by
  rw [← Algebra.algebraMap_eq_smul_one]
  exact ((exteriorZero R V).symm_apply_apply x).symm

theorem operator_eq_scalar (f : Ops R V) : f = scalar (exteriorZero R V (f 1)) := by
  apply LinearMap.ext
  intro x
  calc
    f x = exteriorZero R V x • f 1 := by
      conv_lhs => rw [exterior_eq_smul_one R V x, map_smul]
    _ = exteriorZero R V x • (exteriorZero R V (f 1) • 1) := by
      conv_lhs => rw [exterior_eq_smul_one R V (f 1)]
    _ = exteriorZero R V (f 1) • (exteriorZero R V x • 1) := by
      simp only [smul_smul, mul_comm (exteriorZero R V x)]
    _ = scalar (exteriorZero R V (f 1)) x := by
      rw [scalar_apply, ← exterior_eq_smul_one R V x]

end Zero

def finSplit (R : Type*) [CommRing R] (n : ℕ) :
    (Fin (n + 1) → R) ≃ₗ[R] (Fin n → R) × R where
  toFun f := (fun j ↦ f j.succ, f 0)
  invFun y := Fin.cons (α := fun _ : Fin (n + 1) ↦ R) y.2 y.1
  left_inv f := by
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact Fin.cons_zero _ _
    · exact Fin.cons_succ _ _ _
  right_inv y := by
    apply Prod.ext
    · funext j
      change Fin.cons (α := fun _ : Fin (n + 1) ↦ R) y.2 y.1 j.succ = y.1 j
      exact Fin.cons_succ (α := fun _ : Fin (n + 1) ↦ R) y.2 y.1 j
    · change Fin.cons (α := fun _ : Fin (n + 1) ↦ R) y.2 y.1 0 = y.2
      exact Fin.cons_zero (α := fun _ : Fin (n + 1) ↦ R) y.2 y.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def piCongr (R : Type*) [CommRing R] {I J : Type*} (e : I ≃ J) :
    (I → R) ≃ₗ[R] (J → R) where
  toFun f j := f (e.symm j)
  invFun g i := g (e i)
  left_inv f := by funext i; simp
  right_inv g := by funext j; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

#print axioms exteriorCongr_contract
#print axioms operatorCongr_contract
#print axioms operator_eq_scalar
#print axioms finSplit
#print axioms piCongr

end

end HigherReconstruction.ExteriorCoordinates

