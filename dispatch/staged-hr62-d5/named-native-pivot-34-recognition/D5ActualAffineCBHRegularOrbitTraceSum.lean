import D5ActualAffineCBHRegularOrbitMatrices

/-! The actual sum of regular-orbit matrices has only the identity
group word contributing to trace, including at the origin. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation.RegularOrbit

open scoped BigOperators
universe u v
variable {G : Type u} [Group G] [Fintype G] [DecidableEq G]
variable {A : Type v} [Semiring A] [MulSemiringAction G A]

def orbitWordSum (coeff : G → A) : Matrix G G A :=
  ∑ g : G, orbitDiag (coeff g) * leftPerm A g

theorem trace_orbitWordSum (coeff : G → A) :
    Matrix.trace (orbitWordSum coeff) = ∑ h : G, h⁻¹ • coeff 1 := by
  rw [orbitWordSum, Matrix.trace_sum]
  simp only [trace_orbitDiag_leftPerm]
  rw [Finset.sum_eq_single 1]
  · rw [if_pos rfl]
  · intro g _ hg
    rw [if_neg hg]
  · intro hg
    exact False.elim (hg (Finset.mem_univ _))

theorem leftPerm_sum_entry (i j : G) : (∑ g : G, leftPerm A g) i j = 1 := by
  rw [Matrix.sum_apply, Finset.sum_eq_single (i * j⁻¹)]
  · have hi : i = (i * j⁻¹) * j := by rw [mul_assoc, inv_mul_cancel, mul_one]
    rw [leftPerm_entry, if_pos hi]
  · intro g _ hg
    have hne : i ≠ g * j := by
      intro h
      apply hg
      rw [h, mul_assoc, mul_inv_cancel, mul_one]
    rw [leftPerm_entry, if_neg hne]
  · intro hg
    exact False.elim (hg (Finset.mem_univ _))

#print axioms trace_orbitWordSum
#print axioms leftPerm_sum_entry
end RegularOrbit
