import Mathlib.Algebra.Group.Pi.Lemmas

/-! A `Pi.single` coordinate does not change with its decidability
witness. Keep this independent of the End algebra and Raw models. -/
namespace HigherReconstruction.FiniteQuotient.Recognition
universe u v
variable {I : Type u} {k : Type v} [Zero k]

theorem originalPiSingle_decidableEq_congr
    (d₀ d₁ : DecidableEq I) (i : I) (x : k) :
    @Pi.single I (fun _ => k) _ d₀ i x = @Pi.single I (fun _ => k) _ d₁ i x := by
  have h : d₀ = d₁ := by
    funext j l
    exact Subsingleton.elim _ _
  exact congrArg (fun d : DecidableEq I => @Pi.single I (fun _ => k) _ d i x) h

#print axioms originalPiSingle_decidableEq_congr
end HigherReconstruction.FiniteQuotient.Recognition
