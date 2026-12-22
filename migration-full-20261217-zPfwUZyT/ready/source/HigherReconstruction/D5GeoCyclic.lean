import HigherReconstruction.D5GeoDetour
import Mathlib.Tactic.Module

/-!
# Backtrack traces for all exponents, with zeroth powers in the corners

τ may be any linear trace. It need not be scalar-valued, multiplicative,
faithful, or nondegenerate. In particular it may be a cocentre projection.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Moment
open CompletedQuotient
open CompletedGinzburg (finish finish_append composable_append)
open CompletedPathProduct (coeffs sumCuts sumCuts_only_first sumCuts_only_last)

open Edge
namespace Diagram
variable {R S : Type*} [CommRing R] [Ring S] [Algebra R S]
  {b : Weyl.Vec R} (D : Diagram b S)

variable {T : Type*} [AddCommGroup T] [Module R T]
  (τ : S →ₗ[R] T) (cyc : ∀ x y, τ (x*y) = τ (y*x))

theorem cross_pow {p u v : S} (e : u*p=p*v) (n : ℕ) : u^n*p=p*v^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,mul_assoc,e,← mul_assoc,ih,mul_assoc,pow_succ]

include cyc in
theorem cycle_power {p q u v : S} (e : u*p=p*v) (n : ℕ) :
    τ (v^n*(q*p)) = τ (u^n*(p*q)) := by
  rw [← mul_assoc,cyc _ p,← mul_assoc,← cross_pow e,mul_assoc]

include cyc in
theorem steps (p q u v e f : S) (r : R) (ea : u*e=u) (fb : v*f=v)
    (hu : u=p*q+r • e) (hv : v=q*p+r • f) (eq : u*p=p*v) (n : ℕ) :
    τ (v^n*f) = τ (u^n*e) + r^n • (τ f - τ e) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,mul_assoc,mul_assoc,fb,ea]
    have g : τ (v^n*v) = τ (v^n*(q*p)) + r • τ (v^n*f) := by
      conv_lhs => rhs; rhs; rw [hv]
      rw [mul_add,mul_smul_comm,map_add,map_smul]
    have g' : τ (u^n*u) = τ (u^n*(p*q)) + r • τ (u^n*e) := by
      conv_lhs => rhs; rhs; rw [hu]
      rw [mul_add,mul_smul_comm,map_add,map_smul]
    rw [g,g',cycle_power τ cyc eq,ih,smul_add,smul_smul,pow_succ',add_assoc]

def B (i : V) : T :=
  ![τ (D.E 0),τ (D.E 1) - τ (D.E 0),τ (D.E 2) - τ (D.E 1),
    τ (D.E 3) + τ (D.E 4) - τ (D.E 2),τ (D.E 4) - τ (D.E 3)] i

def eval (a : Weyl.Vec R) : T :=
  a 0 • τ (D.E 0) + a 1 • τ (D.E 1) + a 2 • τ (D.E 2) +
    a 3 • τ (D.E 3) + a 4 • τ (D.E 4)

theorem eval_basis (a : Weyl.Vec R) :
    D.eval τ (Weyl.momentE a) =
    a 0 • D.B τ 0 + a 1 • D.B τ 1 + a 2 • D.B τ 2 + a 3 • D.B τ 3 + a 4 • D.B τ 4 := by
  simp [B,eval,Weyl.momentE]
  module

theorem B3 : τ (D.E 2) = D.B τ 0 + D.B τ 1 + D.B τ 2 := by simp [B]

theorem B4 : D.B τ 3 - D.B τ 4 = (2:R) • τ (D.E 3) - τ (D.E 2) := by
  simp [B]; module

theorem B5 : D.B τ 3 + D.B τ 4 = (2:R) • τ (D.E 4) - τ (D.E 2) := by
  simp [B]; module

theorem pow_first (n : ℕ) : τ (D.w₁^n*D.E 0) = b 0^n • D.B τ 0 := by
  have a : D.w₁^n*D.E 0 = b 0^n • D.E 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',mul_assoc,ih,mul_smul_comm,w₁,smul_mul_assoc,D.idem,smul_smul,pow_succ]
  rw [a,map_smul];rfl

include cyc

theorem pow_second (n : ℕ) :
    τ (D.w₂^n*D.E 1) = b 0^n • D.B τ 0 + b 1^n • D.B τ 1 := by
  have h₁ : D.w₁ * D.E 0 = D.w₁ := by rw [w₁,smul_mul_assoc,D.idem]
  have h₂ : D.w₂ * D.E 1 = D.w₂ := by
    erw [w₂,add_mul,mul_assoc,D.target u₁,smul_mul_assoc,D.idem]
  rw [steps τ cyc _ _ _ _ _ _ _ h₁ h₂ D.w₁_alt rfl D.cross_u₁,D.pow_first];rfl

theorem pow_third (n : ℕ) :
    τ (D.w^n*D.E 2) = b 0^n • D.B τ 0 + b 1^n • D.B τ 1 + b 2^n • D.B τ 2 := by
  have h₂ : D.w₂ * D.E 1 = D.w₂ := by
    erw [w₂,add_mul,mul_assoc,D.target u₁,smul_mul_assoc,D.idem]
  rw [steps τ cyc _ _ _ _ _ _ _ h₂ D.right_w D.w₂_alt rfl D.cross_u₂,D.pow_second τ cyc];rfl

theorem backtrace (n : ℕ) (hn : 0 < n) :
    τ (D.w^n) = b 0^n • D.B τ 0 + b 1^n • D.B τ 1 + b 2^n • D.B τ 2 := by
  have h : D.w^n * D.E 2 = D.w^n := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [pow_succ,mul_assoc,D.right_w]
  rw [← h,D.pow_third τ cyc]


end Diagram

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
