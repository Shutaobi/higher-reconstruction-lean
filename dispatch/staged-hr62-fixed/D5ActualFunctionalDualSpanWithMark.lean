import D5ActualFunctionalRankOneOnOpen
import Mathlib.Algebra.BigOperators.Fin

/-! Include the original marked functional in an already generating
finite family without changing the span on the actual open.
The extra coefficient is exactly zero on that same section ring. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open scoped BigOperators

universe u
variable {X : Scheme.{u}} {T : X.Modules} {r : ℕ}

theorem nativeActualFunctional_dualSpan_cons (W : X.Opens)
    (p₀ : T ⟶ nativeStructureModule X) (p : Fin r → (T ⟶ nativeStructureModule X))
    (span : ∀ l : chartSections W T →ₗ[chartRing W] chartRing W,
      ∃ a : Fin r → chartRing W, ∀ x : chartSections W T,
        l x = ∑ i, a i * nativeActualFunctionalAt W (p i) x) :
    ∀ l : chartSections W T →ₗ[chartRing W] chartRing W,
      ∃ a : Fin (r + 1) → chartRing W, ∀ x : chartSections W T,
        l x = ∑ i, a i * nativeActualFunctionalAt W (Fin.cons p₀ p i) x := by
  intro l
  obtain ⟨a, ha⟩ := span l
  refine ⟨Fin.cons 0 a, fun x => ?_⟩
  calc
    l x = ∑ i : Fin r, a i * nativeActualFunctionalAt W (p i) x := ha x
    _ = ∑ i : Fin (r + 1), Fin.cons 0 a i * nativeActualFunctionalAt W (Fin.cons p₀ p i) x := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, zero_mul, zero_add]

#print axioms nativeActualFunctional_dualSpan_cons
end HigherReconstruction.D5ActualAffine
end
