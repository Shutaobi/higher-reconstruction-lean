import HigherReconstruction.GZLiteralGamma
import HigherReconstruction.HR67GZOriginalTimeVertexGate

/-! Lower word-length support for the actual Ginzburg generator rows.
Normality only removes the short output of the reverse row: it does
not confine that row to the quadratic length of the time differential. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedQuotient CompletedGinzburg Moser
open scoped Classical
universe u
variable {k I J : Type u} [Field k] {q : GradedQuiver I J}

theorem originalGradient_zero_below_two {W : Series k J} (hW : Normal q W)
    (a : J) (p : (gamma q).Path) (hp : p.arrows.length < 2) :
    gradient q W a p = 0 := by
  by_cases hs : p.start = q.dst a
  · by_cases hv : ∃ w : List J, w.map original = p.arrows
    · obtain ⟨w, hw⟩ := hv
      have hl := congrArg List.length hw
      rw [List.length_map] at hl
      have hz : W (w.length + 1) = 0 := minimal q hW (w.length + 1) (by omega)
      simp only [gradient_letter q W a p hs w hw.symm, hz, map_zero, Finsupp.zero_apply]
    · rw [gradient, if_pos hs]
      exact read_out _ _ _ hv
  · rw [gradient, if_neg hs]

/-- Every one-letter basis word of the very same native model has
differential supported in lengths at least two. For the original
`asGamma E`, the displayed differential is definitionally `E.d`. -/
theorem originalMarkedGamma_letter_d_zero_below_two [Fintype J] {W : Series k J}
    (G : Gamma q W) (a : Letter I J) (p : (gamma q).Path)
    (hp : p.arrows.length < 2) :
    G.gr.d (atom (k:=k) (q:=gamma q) ((gamma q).src a) [a]) p = 0 := by
  rw [← monomial_atom]
  rcases a with ((a | a) | i)
  · change G.gr.d (monomial (gamma q) k (q.src a) [original a]) p = 0
    exact congrFun (G.d_original a) p
  · change G.gr.d (monomial (gamma q) k (q.dst a) [reverse a]) p = 0
    rw [G.d_reverse]
    exact originalGradient_zero_below_two G.normal a p hp
  · change G.gr.d (monomial (gamma q) k i [time i]) p = 0
    rw [G.d_time]
    exact originalTime_bracket_off_length_two Finset.univ i p (ne_of_lt hp)

#print axioms originalGradient_zero_below_two
#print axioms originalMarkedGamma_letter_d_zero_below_two
end HigherReconstruction.PCDual.GZ.Literal
end
