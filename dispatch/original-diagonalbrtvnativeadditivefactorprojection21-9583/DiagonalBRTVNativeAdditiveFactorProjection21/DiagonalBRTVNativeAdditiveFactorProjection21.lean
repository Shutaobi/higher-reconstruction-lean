import Mathlib.Algebra.Group.Equiv.Defs

/-! Evaluation of a factored additive equivalence at an already typed
input. This has no scalar, quotient, cycle, or model premise. -/
namespace HigherReconstruction.DiagonalClasses
universe u v w

theorem addEquiv_apply_of_factors_read21
    {U : Type u} {W : Type v} {V : Type w} [Add U] [Add W] [Add V]
    (R₀ : U ≃+ V) (e : U ≃+ W) (ρ : W ≃+ V)
    (h : R₀ = e.trans ρ) {x : U} {y : W} (hy : e x = y) :
    R₀ x = ρ y :=
  (congrArg (fun p : U ≃+ V => p x) h).trans
    ((AddEquiv.trans_apply e ρ x).trans (congrArg (fun q : W => ρ q) hy))

#print axioms addEquiv_apply_of_factors_read21
end HigherReconstruction.DiagonalClasses
