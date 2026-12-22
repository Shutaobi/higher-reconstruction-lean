import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Ring.Action.Basic

/-! Exact matrix identities for the regular-orbit skew-product test.
Here g sends e_h to e_(g*h), so the function entry in slot h is
h⁻¹ • a. The application to the marked McKay algebra is separate. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation.RegularOrbit

open scoped BigOperators

universe u v
variable {G : Type u} [Group G] [Fintype G] [DecidableEq G]
variable (A : Type v) [Semiring A]

def leftPerm (g : G) : Matrix G G A :=
  Matrix.of fun i j => if i = g * j then 1 else 0

omit [Fintype G] in
theorem leftPerm_entry (g i j : G) :
    leftPerm A g i j = if i = g * j then 1 else 0 :=
  rfl

theorem leftPerm_mul (g h : G) : leftPerm A g * leftPerm A h = leftPerm A (g * h) := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (h * j)]
  · rw [leftPerm_entry A h, if_pos rfl, mul_one, leftPerm_entry, leftPerm_entry, mul_assoc]
  · intro k _ hk
    rw [leftPerm_entry A h, if_neg hk, mul_zero]
  · intro hk
    exact False.elim (hk (Finset.mem_univ _))

variable {A} [MulSemiringAction G A]

def orbitDiag (a : A) : Matrix G G A :=
  Matrix.diagonal fun h : G => h⁻¹ • a

theorem leftPerm_orbitDiag (g : G) (a : A) :
    leftPerm A g * orbitDiag a = orbitDiag (g • a) * leftPerm A g := by
  apply Matrix.ext
  intro i j
  simp only [orbitDiag, Matrix.mul_diagonal, Matrix.diagonal_mul, leftPerm_entry]
  by_cases hij : i = g * j
  · subst i
    have hc : (g * j)⁻¹ * g = j⁻¹ := by
      rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
    rw [if_pos rfl, one_mul, mul_one, ← mul_smul, hc]
  · rw [if_neg hij, zero_mul, mul_zero]

omit [Fintype G] in
theorem orbitDiag_fixed (a : A) (ha : ∀ g : G, g • a = a) :
    orbitDiag (G := G) a = a • (1 : Matrix G G A) := by
  apply Matrix.ext
  intro i j
  by_cases hij : i = j
  · subst j
    simp [orbitDiag, ha]
  · simp [orbitDiag, hij]

theorem trace_orbitDiag_leftPerm (a : A) (g : G) :
    Matrix.trace (orbitDiag a * leftPerm A g) =
      if g = 1 then ∑ h : G, h⁻¹ • a else 0 := by
  simp only [Matrix.trace, Matrix.diag_apply]
  by_cases hg : g = 1
  · subst g
    rw [if_pos rfl]
    apply Finset.sum_congr rfl
    intro i _
    rw [orbitDiag, Matrix.diagonal_mul, leftPerm_entry, one_mul, if_pos rfl, mul_one]
  · rw [if_neg hg]
    apply Finset.sum_eq_zero
    intro i _
    have hi : i ≠ g * i := fun h => hg (mul_right_cancel (show g * i = 1 * i by
      simpa only [one_mul] using h.symm))
    rw [orbitDiag, Matrix.diagonal_mul, leftPerm_entry, if_neg hi, mul_zero]

#print axioms leftPerm_mul
#print axioms leftPerm_orbitDiag
#print axioms orbitDiag_fixed
#print axioms trace_orbitDiag_leftPerm
end RegularOrbit
