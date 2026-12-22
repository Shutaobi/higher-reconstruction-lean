import HigherReconstruction.HR67GZOriginalTimeAggregate

/-! Reassemble the same uncut signed moment from all the actual
per-vertex brackets. Every path is read only in its own start block. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedQuotient CompletedGinzburg
open scoped Classical BigOperators
universe u
variable {k I J : Type u} [Field k] [Fintype I] (q : GradedQuiver I J)

theorem originalUncutMoment_sum_vertex (s : Finset J) :
    (∑ i : I, bracket q k s i) = originalUncutMoment (k:=k) q s := by
  funext p
  rw [Finset.sum_apply]
  calc
    _ = ∑ i : I, if p.start = i then originalUncutMoment (k:=k) q s p else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (congrFun (originalUncutMoment_project (k:=k) q s i) p).symm.trans
        (originalCoefficientVertex_left i (originalUncutMoment (k:=k) q s) p)
    _ = _ := by
      rw [Finset.sum_eq_single_of_mem p.start (Finset.mem_univ p.start)]
      · exact if_pos rfl
      · intro i _ hi
        exact if_neg (Ne.symm hi)

theorem originalTotalTimeCoefficients_grade :
    homogeneous (-2) (originalTotalTimeCoefficients (k:=k) q) := by
  intro p hp
  rw [originalTotalTimeCoefficients, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  have hg : homogeneous (-2) (atom (k:=k) (q:=gamma q) i [time i]) :=
    atom_grade (k:=k) (q:=gamma q) i [time i]
  exact hg p hp

variable [Fintype J]

theorem originalTotalTimeCoefficients_d_of_vertex
    (E : CoefficientDifferential (k:=k) (gamma q))
    (hrows : ∀ i p, E.d (single (q:=q) i [time i]) p = bracket q k Finset.univ i p) :
    E.d (originalTotalTimeCoefficients (k:=k) q) = originalUncutMoment (k:=k) q Finset.univ := by
  have hi (i : I) : E.d (atom (k:=k) (q:=gamma q) i [time i]) = bracket q k Finset.univ i := by
    rw [← originalGammaSingle_eq_atom q i [time i]]
    exact funext (hrows i)
  rw [originalTotalTimeCoefficients, map_sum]
  calc
    _ = ∑ i : I, bracket q k Finset.univ i := Finset.sum_congr rfl (fun i _ => hi i)
    _ = _ := originalUncutMoment_sum_vertex q Finset.univ

theorem originalUncutMoment_cycle_of_vertex
    (E : CoefficientDifferential (k:=k) (gamma q))
    (hrows : ∀ i p, E.d (single (q:=q) i [time i]) p = bracket q k Finset.univ i p) :
    E.d (originalUncutMoment (k:=k) q Finset.univ) = 0 := by
  rw [← originalTotalTimeCoefficients_d_of_vertex q E hrows]
  exact E.sq _

#print axioms originalUncutMoment_sum_vertex
#print axioms originalTotalTimeCoefficients_grade
#print axioms originalTotalTimeCoefficients_d_of_vertex
#print axioms originalUncutMoment_cycle_of_vertex
end HigherReconstruction.PCDual.GZ.Literal
end
