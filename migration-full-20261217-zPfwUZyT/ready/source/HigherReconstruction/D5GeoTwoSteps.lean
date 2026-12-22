import HigherReconstruction.D5GeoInitialRelations

/-! # The thirteen degree-two coefficient tests for the doubled D₅ tree -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Moment
open CompletedQuotient
open CompletedGinzburg (finish finish_append composable_append)
open CompletedPathProduct (coeffs sumCuts sumCuts_only_first sumCuts_only_last)

namespace Disk
open GenericDoubleRoot Singular
variable {K : Type*} [Field K]

open Edge

def orientation : Edge → Bool
  | u₁ | u₂ | Edge.plus | Edge.minus => true
  | _ => false

def weighted (s : Edge → K) : P K :=
  PowerSeries.C (s u₁) • term u₁ + PowerSeries.C (s u₂) • term u₂ +
  PowerSeries.C (s Edge.plus) • term Edge.plus +
  PowerSeries.C (s Edge.minus) • term Edge.minus

theorem weighted_one : weighted (1 : Edge → K) = μ := by
  simp [weighted,μ]

theorem test_loop (j a : Edge) :
    coeff (R:=Base K) (src j) [j,rev j] (arrow a*arrow (rev a)) =
      if j=a then 1 else 0 := by
  by_cases h : j=a
  · subst j; simp [prepend,coeff_arrow]
  · simp [prepend,h]

theorem test_term (j a : Edge) :
    coeff (R:=Base K) (src j) [j,rev j] (term a) =
      (if j=a then 1 else 0) - (if j=rev a then 1 else 0) := by
  have h := test_loop (K:=K) j (rev a)
  rw [rev_rev] at h
  rw [term,map_sub,test_loop,h]

theorem read_edge (s : Edge → K) (j : Edge) :
    coef₀ (src j) [j,rev j] (weighted s) =
      if orientation j then s j else -s (rev j) := by
  simp only [coef₀,weighted,map_add,map_smul,test_term]
  cases j <;> simp [orientation,rev]

theorem no_scalar (s : Edge → K) (v : V) :
    coeff (R:=Base K) v [] (weighted s) = 0 := by
  simp [weighted,term,coeff_mul,sumCuts,coeff_arrow]

theorem no_arrow (a : Weyl.Vec (Base K)) (j : Edge) :
    coeff (R:=Base K) (src j) [j,rev j] (diag a) = 0 := by
  simp [diag,coeff_e]

theorem read_vertex (a : Weyl.Vec (Base K)) (v : V) :
    coeff (R:=Base K) v [] (diag a) = a v := by
  fin_cases v <;> simp [diag,coeff_e]


end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
