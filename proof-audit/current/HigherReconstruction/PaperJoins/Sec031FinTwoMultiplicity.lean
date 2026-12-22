import HigherReconstruction.HHAngularCFRaw9
import Mathlib.Tactic.FinCases

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration
open scoped Classical BigOperators
namespace Unsuspend
namespace FinTwoMultiplicity31

/-- Exact native profiles: two square monomials on distinct exterior directions;
no Euler symbol and no hypothetical Weight.Key needed to construct the profile. -/
def squares : Profile 1 (Fin 2) := fun i => (∅, Finsupp.single i 2)

theorem squares_count (i x : Fin 2) :
    ((squares i).2 x) = if x = i then 2 else 0 := by
  by_cases h : x = i
  · subst x
    simp [squares]
  · simp [squares, h]

theorem squares_multiplicity : multiplicity squares = 4 := by
  unfold multiplicity
  have h (i : Fin 2) : (∏ x : Fin 2, ((squares i).2 x).factorial) = 2 := by
    fin_cases i <;> simp [Fin.prod_univ_succ, squares_count]
  calc
    (∏ i : Fin 2, ∏ x : Fin 2, ((squares i).2 x).factorial) =
        ∏ _i : Fin 2, (2 : ℕ) := Finset.prod_congr rfl (fun i _ => h i)
    _ = 4 := by decide

/-- Literal cardinality of the actual Choices in the actual sum9 index type.
This does not identify an integral or pick a particular numbering of edges. -/
theorem squares_choices (q : Index squares 2) :
    Fintype.card (Choices (frame q.val.1) q.val.2) = 4 := by
  calc
    _ = multiplicity squares := by apply binds.occurrences; exact q.property
    _ = 4 := squares_multiplicity

/-- Distinct two colours at EACH source (the x₁x₂|x₁x₂ control). -/
def mixed : Profile 1 (Fin 2) := fun _ => (∅, Finsupp.single 0 1 + Finsupp.single 1 1)

theorem mixed_count (i x : Fin 2) : ((mixed i).2 x) = 1 := by
  fin_cases x <;> simp [mixed]

theorem mixed_multiplicity : multiplicity mixed = 1 := by
  simp [multiplicity, mixed_count]

theorem mixed_choices (q : Index mixed 2) :
    Fintype.card (Choices (frame q.val.1) q.val.2) = 1 := by
  calc
    _ = multiplicity mixed := by apply binds.occurrences; exact q.property
    _ = 1 := mixed_multiplicity

#print axioms squares_choices
#print axioms mixed_choices
end FinTwoMultiplicity31
end Unsuspend
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration
end
