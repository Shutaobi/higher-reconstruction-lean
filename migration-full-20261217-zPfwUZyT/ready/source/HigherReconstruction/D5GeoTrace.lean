import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Dual.Defs

/-!
# Trace self-duality, including change of trivialization

On a chart the dual of a matrix X is the functional Y ↦ tr(Y X).
We construct the inverse using matrix units over an arbitrary commutative
coefficient ring. The last formula is the usual contragredient rule.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Trace
open Matrix

variable {R I : Type*} [CommRing R] [Fintype I]

def pair : Matrix I I R →ₗ[R] Module.Dual R (Matrix I I R) where
  toFun x := {
    toFun := fun y => trace (y*x)
    map_add' := fun a b => by rw [add_mul,trace_add]
    map_smul' := fun a b => by simp only [smul_mul_assoc,trace_smul,RingHom.id_apply] }
  map_add' a b := by apply LinearMap.ext;intro y; exact (congrArg trace (mul_add y a b)).trans (trace_add _ _)
  map_smul' a b := by
    apply LinearMap.ext
    intro y
    change trace (y*(a • b)) = a • trace (y*b)
    rw [mul_smul_comm,trace_smul]

theorem pair_apply (x y : Matrix I I R) : pair x y = trace (y*x) := rfl

theorem injective : Function.Injective (pair (I:=I) (R:=R)) := by
  intro x y h
  exact Matrix.ext_iff_trace_mul_left.mpr fun z => DFunLike.congr_fun h z

theorem surjective : Function.Surjective (pair (I:=I) (R:=R)) := by
  classical
  intro f
  let x : Matrix I I R := Matrix.of fun i j => f (single j i 1)
  refine ⟨x,LinearMap.ext fun y => ?_⟩
  induction y using Matrix.induction_on' with
  | h_zero => rw [map_zero,map_zero]
  | h_add a b ha hb => rw [map_add,map_add,ha,hb]
  | h_std_basis i j a =>
    rw [pair_apply,trace_single_mul]
    change a • f (single i j 1) = f (single i j a)
    rw [← map_smul,smul_single,smul_eq_mul,mul_one]

def self : Matrix I I R ≃ₗ[R] Module.Dual R (Matrix I I R) :=
  LinearEquiv.ofBijective pair ⟨injective,surjective⟩

theorem self_apply (x y : Matrix I I R) : self x y = trace (y*x) := rfl

theorem conjugate [DecidableEq I] {u v : Matrix I I R} (hv : v*u = 1) (x y : Matrix I I R) :
    self (u*x*v) (u*y*v) = self x y := by
  rw [self_apply,self_apply,mul_assoc (u*y) v,← mul_assoc v,← mul_assoc v,hv,one_mul,
    ← mul_assoc,trace_mul_comm _ v,← mul_assoc v,← mul_assoc v,hv,one_mul]

end Trace

end HigherReconstruction.D5Contact.Formal.Geometry
