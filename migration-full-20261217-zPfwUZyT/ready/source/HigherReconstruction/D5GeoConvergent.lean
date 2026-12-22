import HigherReconstruction.D5GeoIteration
import HigherReconstruction.D5GeoTangentLimit

/-! # Limits of the actual D₅ corrections -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Moment
open CompletedQuotient
open CompletedGinzburg (finish finish_append composable_append)
open CompletedPathProduct (coeffs sumCuts sumCuts_only_first sumCuts_only_last)

namespace Disk
open GenericDoubleRoot Singular
variable {K : Type*} [Field K]

variable {a : Weyl.Vec (Base K)} {y : Space a}

theorem Stage.converge (s : Stage a y 0) :
    ∃ U : Edge → Space a, Tangent a U ∧ moment U = y ∧
      ∀ n, Deep a n (U - (s.tower n).U) := by
  have hx (j : Edge) := complete_quotient a (fun n => (s.tower n).U j)
    (fun n => antitone _ _ (Nat.le_add_right n 2) (s.step n j))
  choose U h using hx
  have d (n : ℕ) : Deep a n (U-(s.tower n).U) := fun j => h j n
  refine ⟨U,tangent_limit (fun n => (s.tower n).reg) d,?_,d⟩
  apply sub_eq_zero.mp
  apply closed_zero
  intro n
  simpa only [sub_sub_sub_cancel_right] using
    (depth a n).sub_mem (moment_difference (d n)) (s.tower n).error

/-- The general lifting calculation through the convergence step. No
    termination or closed-image assumption is required. The choice of
    central T enters the two hypotheses on y, not the recursion. -/
theorem solve_moment (low : ∀ i, a i ∈ ideal K ^ 2) {β : Weyl.Vec K}
    (lead : HasLeading a β) (nd : Weyl.momentE β ≠ 0)
    (y : Space a) (diag : (stdD a).proj y = y) (trivialClass : tr (ideal K) a y = 0)
    (higher : y - π (ideal K) a μ ∈ depth a 3) :
    ∃ U : Edge → Space a, Tangent a U ∧ moment U = y := by
  obtain ⟨p,hp,bp⟩ := exact_arrow y diag trivialClass
  obtain ⟨r,br,hr,he⟩ := normalized_solution low lead nd y p bp hp higher
  let s : Stage a y 0 := ⟨standard a,r,tangent_standard a,br,hr,he⟩
  obtain ⟨U,hu,e,_⟩ := s.converge
  exact ⟨U,hu,e⟩

theorem actual_moment [CharZero K] (c : K) :
    ∃ U : Edge → Target K, Tangent (x K) U ∧ moment U = evaluated c :=
  solve_moment (low 0) (has_leading 0) nondegenerate (evaluated c)
    (Diagram.proj_Evalue _ _) (lift_condition c) (higher_discrepancy c)


end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
