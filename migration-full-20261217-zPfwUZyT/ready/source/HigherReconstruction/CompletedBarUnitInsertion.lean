import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Algebra.Exact
import Mathlib.Tactic.Abel

/-!
# The actual unit insertion in the one-sided bar resolution

In §6.1, lines 2573–2582, the ordinary augmented tensor terms
are T₀ = N, Tₙ₊₁ = Tₙ ⊗ₖ R. N is a right R-module here using
commutativity of R. The differential is the actual face
differential with the augmentation as its zeroth map. The
contracting homotopy is k-linear, not asserted to be R-linear.
-/

noncomputable section

namespace HigherReconstruction.CompletedBarUnitInsertion

universe u

open LinearMap
open scoped TensorProduct

variable (k R N : Type u) [CommRing k] [CommRing R] [Algebra k R]
  [AddCommGroup N] [Module k N] [Module R N] [IsScalarTower k R N]

structure ModuleData (k : Type u) [CommRing k] where
  carrier : Type u
  [add : AddCommGroup carrier]
  [mod : Module k carrier]

attribute [instance] ModuleData.add ModuleData.mod

@[reducible] def termData : ℕ → ModuleData k
  | 0 => ⟨N⟩
  | n+1 => ⟨(termData n).carrier ⊗[k] R⟩

abbrev Term (n : ℕ) : Type u := (termData k R N n).carrier

local notation "T" => Term k R N

/-- Last face: multiply the adjacent final R coefficients, or act on
N for the augmentation. -/
def last : (n : ℕ) → T (n+1) →ₗ[k] T n
  | 0 => TensorProduct.lift ((Algebra.lsmul k k N : R →ₐ[k] Module.End k N).toLinearMap.flip)
  | n+1 => ((LinearMap.mul' k R).lTensor (T n)).comp
      (TensorProduct.assoc k (T n) R R).toLinearMap

@[simp] theorem last_zero_tmul (x : N) (r : R) :
    last k R N 0 (x ⊗ₜ[k] r) = r • x := rfl

@[simp] theorem last_succ_tmul (n : ℕ) (x : T n) (r s : R) :
    last k R N (n+1) (x ⊗ₜ[k] r ⊗ₜ[k] s) = x ⊗ₜ[k] (r*s) := rfl

def rightAct (n : ℕ) (x : T n) (r : R) : T n := last k R N n (x ⊗ₜ[k] r)

@[simp] theorem rightAct_zero (x : N) (r : R) : rightAct k R N 0 x r = r • x := rfl

@[simp] theorem rightAct_succ (n : ℕ) (x : T n) (r s : R) :
    rightAct k R N (n+1) (x ⊗ₜ[k] r) s = x ⊗ₜ[k] (r*s) := rfl

@[simp] theorem rightAct_add (n : ℕ) (x y : T n) (r : R) :
    rightAct k R N n (x+y) r = rightAct k R N n x r + rightAct k R N n y r := by
  simp only [rightAct,TensorProduct.add_tmul,map_add]

@[simp] theorem rightAct_zero_arg (n : ℕ) (r : R) : rightAct k R N n 0 r = 0 := by
  simp [rightAct]

@[simp] theorem rightAct_smul (n : ℕ) (c : k) (x : T n) (r : R) :
    rightAct k R N n (c • x) r = c • rightAct k R N n x r := by
  simp only [rightAct,← TensorProduct.smul_tmul',map_smul]

theorem rightAct_assoc (n : ℕ) (x : T n) (r s : R) :
    rightAct k R N n (rightAct k R N n x r) s = rightAct k R N n x (r*s) := by
  cases n with
  | zero => simp [mul_smul,mul_comm r s]
  | succ n =>
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a r' => rw [rightAct_succ,rightAct_succ,rightAct_succ,mul_assoc]
    | add a b ha hb => rw [rightAct_add,rightAct_add,rightAct_add,ha,hb]

@[simp] theorem rightAct_one (n : ℕ) (x : T n) : rightAct k R N n x 1 = x := by
  cases n with
  | zero => simp
  | succ n =>
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a r => simp
    | add a b ha hb => rw [rightAct_add,ha,hb]

def sign (n : ℕ) : k := (-1 : k)^n

@[simp] theorem sign_zero : sign k 0 = 1 := pow_zero _

theorem sign_succ (n : ℕ) : sign k (n+1) = -sign k n := by
  simp only [sign,pow_succ,mul_neg,mul_one]

theorem sign_sq (n : ℕ) : sign k n * sign k n = 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sign_succ,neg_mul_neg,ih]

/-- Add the last signed face to the earlier faces tensored with the
identity. This is the left-associated tensor presentation of the bar. -/
def D : (n : ℕ) → T (n+1) →ₗ[k] T n
  | 0 => last k R N 0
  | n+1 => (show T (n+2) →ₗ[k] T (n+1) from (D n).rTensor R) +
      sign k (n+1) • last k R N (n+1)

@[simp] theorem D_zero (x : T 1) : D k R N 0 x = last k R N 0 x := rfl

theorem D_succ (n : ℕ) (x : T (n+1)) (r : R) :
    D k R N (n+1) (x ⊗ₜ[k] r) =
      (show T (n+1) from D k R N n x ⊗ₜ[k] r) + sign k (n+1) • rightAct k R N (n+1) x r := rfl

/-- The differential is compatible with right multiplication, even
though the unit-insertion homotopy is not. -/
theorem D_rightAct (n : ℕ) (x : T (n+1)) (r : R) :
    D k R N n (rightAct k R N (n+1) x r) =
      rightAct k R N n (D k R N n x) r := by
  cases n with
  | zero =>
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a s =>
      change (s*r) • a = r • (s • a)
      rw [mul_comm s r,mul_smul]
    | add a b ha hb => rw [rightAct_add,map_add,map_add,rightAct_add,ha,hb]
  | succ n =>
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a s =>
      rw [rightAct_succ,D_succ,D_succ,rightAct_add,rightAct_smul,
        rightAct_succ,rightAct_assoc]
    | add a b ha hb => rw [rightAct_add,map_add,map_add,rightAct_add,ha,hb]


theorem D_sq (n : ℕ) (x : T (n+2)) :
    D k R N n (D k R N (n+1) x) = 0 := by
  induction n with
  | zero =>
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a r =>
      rw [D_succ,map_add,map_smul,D_rightAct,sign_succ,sign_zero,neg_smul,one_smul]
      exact add_neg_cancel _
    | add a b ha hb => simp only [map_add,ha,hb,zero_add]
  | succ n ih =>
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a r =>
      rw [D_succ k R N (n+1) a r,map_add,map_smul,D_rightAct,D_succ,ih,
        TensorProduct.zero_tmul,zero_add,sign_succ k (n+1),neg_smul,add_neg_cancel]
    | add a b ha hb => simp only [map_add,ha,hb,zero_add]

/-- Append the unit on the right. -/
def insertUnit (n : ℕ) : T n →ₗ[k] T (n+1) :=
  (TensorProduct.mk k (T n) R).flip 1

omit [Module R N] [IsScalarTower k R N] in
@[simp] theorem insertUnit_apply (n : ℕ) (x : T n) :
    insertUnit k R N n x = x ⊗ₜ[k] (1:R) := rfl

def S (n : ℕ) : T n →ₗ[k] T (n+1) := sign k n • insertUnit k R N n

theorem augmentation_section (x : N) : D k R N 0 (S k R N 0 x) = x := by
  rw [S,sign_zero,one_smul,D_zero,insertUnit_apply,last_zero_tmul,one_smul]

/-- The signed unit insertion contracts every actual tensor degree. -/
theorem contraction (n : ℕ) (x : T (n+1)) :
    D k R N (n+1) (S k R N (n+1) x) + S k R N n (D k R N n x) = x := by
  simp only [S,LinearMap.smul_apply,map_smul,insertUnit_apply]
  rw [D_succ k R N n x 1,rightAct_one,smul_add,smul_smul,sign_sq,one_smul,sign_succ,neg_smul]
  abel

theorem augmentation_onto : Function.Surjective (D k R N 0) :=
  fun x => ⟨S k R N 0 x,augmentation_section k R N x⟩

theorem exact_pair (n : ℕ) : Function.Exact (D k R N (n+1)) (D k R N n) := by
  intro x
  constructor
  · intro hx
    refine ⟨S k R N (n+1) x, ?_⟩
    have he := contraction k R N n x
    rwa [hx,map_zero,add_zero] at he
  · rintro ⟨x,rfl⟩
    exact D_sq k R N n x

#print axioms D_rightAct
#print axioms D_sq
#print axioms augmentation_section
#print axioms contraction
#print axioms exact_pair

end HigherReconstruction.CompletedBarUnitInsertion
