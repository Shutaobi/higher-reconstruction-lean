import HigherReconstruction.HHBlockField
import Mathlib.Algebra.Polynomial.Degree.Definitions

/-! The frozen root input is written in natDegree; use an actual
ordinary-degree polynomial root witness on the same field and the
same polynomial. This file does not provide algebraic closedness. -/
noncomputable section
namespace HigherReconstruction.HHPrimitive.Block
universe u
variable {k : Type u} [Field k]

theorem rootCondition_of_samePolynomialDegreeWitness21
    (witness : ∀ p : Polynomial k, p.degree ≠ 0 → ∃ x : k, p.IsRoot x) :
    RootCondition k := by
  intro p hp
  exact witness p (Polynomial.degree_ne_of_natDegree_ne (p := p) hp)

#print axioms rootCondition_of_samePolynomialDegreeWitness21
end HigherReconstruction.HHPrimitive.Block
end
