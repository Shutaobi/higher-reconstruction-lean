import HigherReconstruction.HR67GZOriginalTimeAggregate

/-! Match VdB (10.7) on the same uncut pseudocompact object and read the
per-vertex original differential without any per-vertex time premise. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor
open scoped Classical BigOperators
variable {k J : Type} [Field k] {q : GradedQuiver (Option Unit) J}
variable (E : CoefficientDifferential (k:=k) (gamma q))

private theorem originalPCChart_atom (i : Option Unit) (w : List (Letter (Option Unit) J)) :
    chart.values ((E.differential.pathChart (none : Option Unit)).single i w) = atom i w := by
  change (E.differential.pathChart (none : Option Unit)).values
    ((E.differential.pathChart (none : Option Unit)).single i w) = _
  rw [PathChart.single, LinearEquiv.apply_symm_apply]
  all_goals
    funext p
    by_cases h : p.start = i ∧ p.arrows = w
    · simp [atom, h]
    · simp [atom, h]

/-- The sum of all time loops, including the one at the actual free mark. -/
def originalTotalPCTime : Dual k (Test k (Option Unit) (Letter (Option Unit) J) (gamma q)) :=
  ∑ i : Option Unit, (E.differential.pathChart (none : Option Unit)).single i [time i]

/-- The sum of doubled-arrow commutators in the same original PC chart. -/
def originalTotalPCMoment [Fintype J] :
    Dual k (Test k (Option Unit) (Letter (Option Unit) J) (gamma q)) :=
  let C := E.differential.pathChart (none : Option Unit)
  ∑ a : J, (convolution (C.single (q.src a) [original a]) (C.single (q.dst a) [reverse a]) -
    convolution (C.single (q.dst a) [reverse a]) (C.single (q.src a) [original a]))

theorem originalTotalPCTime_coeff :
    chart.values (originalTotalPCTime E) = originalTotalTimeCoefficients (k:=k) q := by
  rw [originalTotalPCTime, originalTotalTimeCoefficients, map_sum]
  exact Finset.sum_congr rfl (fun i _ => originalPCChart_atom E i [time i])

theorem originalTotalPCMoment_coeff [Fintype J] :
    chart.values (originalTotalPCMoment E) = originalUncutMoment (k:=k) q Finset.univ := by
  rw [originalTotalPCMoment, originalUncutMoment, map_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp only [map_sub, CoefficientDifferential.coeff_mul, originalPCChart_atom,
    originalUncutMomentTerm]

theorem originalPCTime_d_from_total_moment [Fintype J]
    (h : ((E.differential.pc (none : Option Unit)).space.data.pc.d) (originalTotalPCTime E) =
      originalTotalPCMoment E) (i : Option Unit) :
    (E.differential.pathChart (none : Option Unit)).values
        (((E.differential.pc (none : Option Unit)).space.data.pc.d)
          ((E.differential.pathChart (none : Option Unit)).single i [time i])) =
      bracket q k Finset.univ i := by
  have hcoeff : E.d (originalTotalTimeCoefficients (k:=k) q) =
      originalUncutMoment (k:=k) q Finset.univ := by
    rw [← originalTotalPCTime_coeff E, ← E.read_d (none : Option Unit) (originalTotalPCTime E), h]
    exact originalTotalPCMoment_coeff E
  rw [E.read_d, originalPCChart_atom, ← originalGammaSingle_eq_atom q i [time i]]
  exact originalTime_from_total_moment q E hcoeff i

theorem originalPCTime_off_length_two_of_total_moment [Fintype J]
    (h : ((E.differential.pc (none : Option Unit)).space.data.pc.d) (originalTotalPCTime E) =
      originalTotalPCMoment E) (i : Option Unit) (p : (gamma q).Path)
    (hp : p.arrows.length ≠ 2) :
    (E.differential.pathChart (none : Option Unit)).values
        (((E.differential.pc (none : Option Unit)).space.data.pc.d)
          ((E.differential.pathChart (none : Option Unit)).single i [time i])) p = 0 := by
  rw [originalPCTime_d_from_total_moment E h i]
  exact originalTime_bracket_off_length_two Finset.univ i p hp

#print axioms originalTotalPCTime_coeff
#print axioms originalTotalPCMoment_coeff
#print axioms originalPCTime_d_from_total_moment
#print axioms originalPCTime_off_length_two_of_total_moment
end HigherReconstruction.PCDual.GZ.Literal
end
