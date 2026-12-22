import HigherReconstruction.D5GeoCartan
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Ring

/-! Critical point equations for the literal signed Cartan family
of the manuscript. The forward reduction uses no inversion, and the
reverse proof treats Y=0 separately from Y≠0. -/
open Polynomial
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl
universe u
variable {K : Type u} [Field K]

def ActualFamilyCriticalPoint (b : Vec K) (x y z : K) : Prop :=
  familyH b x y z = 0 ∧ 2 * x = 0 ∧
    z ^ 2 + (familyG b).derivative.eval y = 0 ∧ 2 * (y * z + orbitProduct b) = 0

theorem actualFamilyF_eval_signed (b : Vec K) (y : K) :
    (familyF b).eval y = y * (familyG b).eval y - (orbitProduct b)^2 := by
  have h := family_eval b y
  rw [family_zero, sub_neg_eq_add] at h
  exact (eq_sub_iff_add_eq).mpr h.symm

theorem actualFamilyF_derivative_eval (b : Vec K) (y : K) :
    (familyF b).derivative.eval y = (familyG b).eval y + y * (familyG b).derivative.eval y := by
  have h := family_relation b
  rw [family_zero, map_neg, sub_neg_eq_add] at h
  have e : familyF b = X * familyG b - C ((orbitProduct b)^2) :=
    (eq_sub_iff_add_eq).mpr h.symm
  have hd := congrArg (fun p : Polynomial K => p.derivative.eval y) e
  simpa only [derivative_sub, derivative_C, sub_zero, derivative_mul, derivative_X,
    one_mul, eval_add, eval_mul, eval_X] using hd

variable [CharZero K]

theorem actualFamilyCriticalPoint_x_zero {b : Vec K} {x y z : K}
    (h : ActualFamilyCriticalPoint b x y z) : x = 0 :=
  (mul_eq_zero.mp h.2.1).resolve_left two_ne_zero

theorem actualFamilyCriticalPoint_doubleRoot {b : Vec K} {x y z : K}
    (h : ActualFamilyCriticalPoint b x y z) :
    (familyF b).eval y = 0 ∧ (familyF b).derivative.eval y = 0 := by
  have hx := actualFamilyCriticalPoint_x_zero h
  have hz : y * z + orbitProduct b = 0 := (mul_eq_zero.mp h.2.2.2).resolve_left two_ne_zero
  have hp : orbitProduct b = -(y * z) := by
    calc
      _ = (y * z + orbitProduct b) - y * z := by ring
      _ = _ := by rw [hz, zero_sub]
  have hg : (familyG b).eval y = y * z^2 := by
    calc
      _ = familyH b x y z + y * z^2 := by rw [familyH, hx, hp]; ring
      _ = _ := by rw [h.1, zero_add]
  have hd : (familyG b).derivative.eval y = -(z^2) := by
    calc
      _ = (z^2 + (familyG b).derivative.eval y) - z^2 := by ring
      _ = _ := by rw [h.2.2.1, zero_sub]
  constructor
  · rw [actualFamilyF_eval_signed, hg, hp]
    ring
  · rw [actualFamilyF_derivative_eval, hg, hd]
    ring

omit [CharZero K] in
theorem actualFamilyCriticalPoint_at_nonzero_root (b : Vec K) (y : K) (hy : y ≠ 0)
    (hF : (familyF b).eval y = 0) (hD : (familyF b).derivative.eval y = 0) :
    ActualFamilyCriticalPoint b 0 y (-(orbitProduct b) / y) := by
  let z := -(orbitProduct b) / y
  have hz : y * z = -orbitProduct b := by
    unfold z
    rw [mul_comm y, div_mul_cancel₀ _ hy]
  have hP : orbitProduct b = -(y * z) := by rw [hz, neg_neg]
  have hG : (familyG b).eval y = y * z^2 := by
    apply mul_left_cancel₀ hy
    calc
      _ = (familyF b).eval y - (familyF b).eval 0 := family_eval b y
      _ = (orbitProduct b)^2 := by rw [hF, family_zero, zero_sub, neg_neg]
      _ = (y * z)^2 := by rw [hz, neg_sq]
      _ = _ := by ring
  have hD' := actualFamilyF_derivative_eval b y
  rw [hD, hG] at hD'
  have hG' : (familyG b).derivative.eval y = -(z^2) := by
    apply mul_left_cancel₀ hy
    calc
      _ = (y * z^2 + y * (familyG b).derivative.eval y) - y * z^2 := by ring
      _ = _ := by rw [← hD']; ring
  change ActualFamilyCriticalPoint b 0 y z
  refine ⟨?_, by ring, ?_, ?_⟩
  · unfold familyH
    rw [hG, hP]
    ring
  · rw [hG']
    ring
  · rw [hz]
    ring

omit [CharZero K] in
theorem actualFamilyCriticalPoint_at_zero_root (b : Vec K)
    (hF : (familyF b).eval 0 = 0) (hD : (familyF b).derivative.eval 0 = 0)
    (hsquare : ∃ z : K, z^2 = -((familyG b).derivative.eval 0)) :
    ∃ z : K, ActualFamilyCriticalPoint b 0 0 z := by
  have hP' : (orbitProduct b)^2 = 0 := neg_eq_zero.mp ((family_zero b).symm.trans hF)
  have hP : orbitProduct b = 0 := by
    rw [pow_two] at hP'
    exact (mul_eq_zero.mp hP').elim id id
  have hG : (familyG b).eval 0 = 0 := by
    have h := (actualFamilyF_derivative_eval b 0).symm
    simpa only [hD, zero_mul, add_zero] using h
  obtain ⟨z, hz⟩ := hsquare
  refine ⟨z, ?_, ?_, ?_, ?_⟩
  · simp only [familyH, hG, hP]
    ring
  · ring
  · rw [hz]
    ring
  · rw [hP]
    ring

/-- Over an algebraically closed field the supplied square-root
condition is automatic; at a nonzero root no such condition is used. -/
theorem actualFamilyCriticalPoint_exists_iff_doubleRoot (b : Vec K)
    (hsquare : ∃ z : K, z^2 = -((familyG b).derivative.eval 0)) :
    (∃ x y z, ActualFamilyCriticalPoint b x y z) ↔
      ∃ y : K, (familyF b).eval y = 0 ∧ (familyF b).derivative.eval y = 0 := by
  constructor
  · rintro ⟨x, y, z, h⟩
    exact ⟨y, actualFamilyCriticalPoint_doubleRoot h⟩
  · rintro ⟨y, hF, hD⟩
    by_cases hy : y = 0
    · subst y
      obtain ⟨z, hz⟩ := actualFamilyCriticalPoint_at_zero_root b hF hD hsquare
      exact ⟨0, 0, z, hz⟩
    · exact ⟨0, y, -(orbitProduct b) / y, actualFamilyCriticalPoint_at_nonzero_root b y hy hF hD⟩

theorem actualFamilyCriticalPoint_exists_iff_doubleRoot_exact (b : Vec K) :
    (∃ x y z, ActualFamilyCriticalPoint b x y z) ↔
      ∃ y : K, (familyF b).eval y = 0 ∧ (familyF b).derivative.eval y = 0 ∧
        (y = 0 → ∃ z : K, z^2 = -((familyG b).derivative.eval 0)) := by
  constructor
  · rintro ⟨x, y, z, h⟩
    have hroot := actualFamilyCriticalPoint_doubleRoot h
    refine ⟨y, hroot.1, hroot.2, ?_⟩
    intro hy
    subst y
    refine ⟨z, ?_⟩
    calc
      _ = (z^2 + (familyG b).derivative.eval 0) - (familyG b).derivative.eval 0 := by ring
      _ = _ := by rw [h.2.2.1, zero_sub]
  · rintro ⟨y, hF, hD, hsquare⟩
    by_cases hy : y = 0
    · subst y
      obtain ⟨z, hz⟩ := actualFamilyCriticalPoint_at_zero_root b hF hD (hsquare rfl)
      exact ⟨0, 0, z, hz⟩
    · exact ⟨0, y, -(orbitProduct b) / y, actualFamilyCriticalPoint_at_nonzero_root b y hy hF hD⟩

#print axioms actualFamilyF_eval_signed
#print axioms actualFamilyF_derivative_eval
#print axioms actualFamilyCriticalPoint_x_zero
#print axioms actualFamilyCriticalPoint_doubleRoot
#print axioms actualFamilyCriticalPoint_at_nonzero_root
#print axioms actualFamilyCriticalPoint_at_zero_root
#print axioms actualFamilyCriticalPoint_exists_iff_doubleRoot
#print axioms actualFamilyCriticalPoint_exists_iff_doubleRoot_exact
end HigherReconstruction.D5Contact.Formal.Geometry.Weyl
