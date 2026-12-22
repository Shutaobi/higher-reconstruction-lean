import HigherReconstruction.DiagonalRegularExact
import HigherReconstruction.DiagonalExteriorWord
import HigherReconstruction.CompletedDiagonalRegularity

/-!
# The regular sequence for the true diagonal, including 1−s first

The ratio is not inverted or fixed prematurely. For each coordinate
the formal change z↦z+y reduces the test to cancellation of a variable
in the power series ring on the remaining coordinates.
-/
namespace HigherReconstruction.DiagonalScalar
noncomputable section
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization CompletedDiagonalRegularity
open DiagonalWeights DiagonalRegularCAR DiagonalCurved DiagonalRect DiagonalExterior
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I]
open DiagonalRegularCoefficients

def arranged (s : List I) : List (Option I) := s.map some ++ [none]
abbrev allAxes (I : Type*) [Fintype I] := arranged (enumeration I)

omit [Fintype I] in
theorem arranged_nodup {s : List I} (hs : s.Nodup) : (arranged s).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨List.Nodup.map (Option.some_injective I) hs,List.nodup_singleton _,?_⟩
  intro i hi j hj
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hi
  obtain rfl := List.mem_singleton.mp hj
  exact Option.some_ne_none _

theorem axes_nodup : (allAxes I).Nodup := arranged_nodup (enumeration_nodup I)

theorem axes_mem (i : Option I) : i ∈ allAxes I := by
  cases i with
  | none => exact List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))
  | some i => exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨i,enumeration_all i,rfl⟩))

variable [DecidableEq I]
theorem axes_full : (allAxes I).toFinset = Finset.univ := by
  ext i
  simp only [List.mem_toFinset,Finset.mem_univ,axes_mem]

omit [Fintype I] in
theorem arranged_ideal (s : List I) :
    ideal (baseAxis (k := k)) (arranged s).toFinset = basePrefixIdeal s.toFinset := by
  rw [ideal,basePrefixIdeal]
  congr 1
  ext c
  constructor
  · rintro ⟨j,hj,rfl⟩
    rw [Finset.mem_coe,List.mem_toFinset,arranged,List.mem_append] at hj
    rcases hj with h|h
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
      exact Set.mem_insert_of_mem _ ⟨i,List.mem_toFinset.mpr hi,rfl⟩
    · obtain rfl := List.mem_singleton.mp h
      exact Set.mem_insert _ _
  · rintro (rfl | ⟨i,hi,rfl⟩)
    · exact ⟨none,List.mem_toFinset.mpr (List.mem_append.mpr
        (Or.inr (List.mem_singleton.mpr rfl))),rfl⟩
    · exact ⟨some i,List.mem_toFinset.mpr (List.mem_append.mpr
        (Or.inl (List.mem_map.mpr ⟨i,List.mem_toFinset.mp hi,rfl⟩))),rfl⟩

omit [Fintype I] [DecidableEq I] in
theorem first_regular : Nonzero (baseAxis (k := k) (I := I)) ∅ none := by
  intro c hc
  rw [ideal_empty,Submodule.mem_bot] at hc ⊢
  rw [base_none] at hc
  exact series_const_regular _ (fun _ h => (mul_eq_zero.mp h).resolve_left
    ratio_axis_ne_zero) c hc

theorem sequence_regular (s : List I) (h : s.Nodup) :
    Regular (baseAxis (k := k)) (arranged s) := by
  induction s with
  | nil => exact ⟨first_regular,trivial⟩
  | cons i s ih =>
    obtain ⟨hi,hs⟩ := List.nodup_cons.mp h
    refine ⟨?_,ih hs⟩
    intro c hc
    change baseAxis (some i) * c ∈ ideal (baseAxis (k := k)) (arranged s).toFinset at hc
    change c ∈ ideal (baseAxis (k := k)) (arranged s).toFinset
    rw [arranged_ideal,← basePrefix_kernel,RingHom.mem_ker] at hc ⊢
    rw [map_mul,basePrefix_some,if_neg (by simpa only [List.mem_toFinset] using hi)] at hc
    exact FormalCoordinateErasure.coordinate_regular _ _ hc

theorem all_regular : Regular (baseAxis (k := k)) (allAxes I) :=
  sequence_regular _ (enumeration_nodup I)

#print axioms first_regular
#print axioms all_regular
#print axioms axes_full
end
end HigherReconstruction.DiagonalScalar
