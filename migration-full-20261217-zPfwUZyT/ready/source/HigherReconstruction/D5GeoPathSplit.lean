import HigherReconstruction.D5GeoJointCompact

/-!
# Expanding an infinite series one arrow at a time

Although each tail may be an infinite series, this is a finite sum
in the completed path algebra.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Moment
open CompletedQuotient
open CompletedGinzburg (finish finish_append composable_append)
open CompletedPathProduct (coeffs sumCuts sumCuts_only_first sumCuts_only_last)

variable {R : Type*} [CommRing R]

theorem decomposition (x : Paths R) :
    x = (∑ i : V, coeff (R:=R) i [] x • e i) +
        ∑ a : Edge, arrow a * lstrip a x := by
  apply ext
  intro v s
  rw [map_add,map_sum,map_sum]
  cases s with
  | nil =>
    simp [coeff_mul,coeff_arrow,sumCuts,coeff_e,mul_ite]
  | cons a w =>
    simp only [map_smul,coeff_e,List.cons_ne_nil,and_false,if_false,smul_zero,
      Finset.sum_const_zero,zero_add]
    rw [Finset.sum_eq_single a]
    · exact (left_nonempty x v a w).symm
    · intro a' _ he
      rw [prepend,if_neg (fun h => he h.2.symm)]
    · simp

theorem quotient_split {I : Ideal R} {b : Weyl.Vec R} (x : A I b) :
    ∃ (r : V → R) (u : Edge → A I b),
      x = (∑ i, r i • vtx I b i) + ∑ a, arr I b a * u a := by
  obtain ⟨y,rfl⟩ := surj I b x
  refine ⟨fun i => coeff (R:=R) i [] y,fun a => π I b (lstrip a y),?_⟩
  have h := congrArg (π I b) (decomposition y)
  simp only [map_add,map_sum,map_smul,map_mul] at h
  exact h


end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
