import HigherReconstruction.D5GeoLeadingMoment
import HigherReconstruction.D5GeoMomentJets

/-! # Joint completeness, first on paths and then on A_b -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Moment
open CompletedQuotient
open CompletedGinzburg (finish finish_append composable_append)
open CompletedPathProduct (coeffs sumCuts sumCuts_only_first sumCuts_only_last)

namespace Disk
open GenericDoubleRoot Singular
variable {K : Type*} [Field K]

open Filtered
abbrev P (K : Type*) [Field K] := Paths (Base K)

def F (K : Type*) [Field K] (n : ℕ) : Submodule (Base K) (P K) :=
  (level (ideal K) n).restrictScalars (Base K)

theorem F_zero : F K 0 = ⊤ := by
  apply top_unique
  intro x _ v s
  simp only [Nat.zero_sub,pow_zero,Ideal.one_eq_top]
  trivial

theorem F_anti : Antitone (F K) := fun _ _ h _ hx => level_antitone (ideal K) h hx

theorem F_iff (x : P K) (n : ℕ) : x ∈ F K n ↔
    ∀ (v : V) (w : List Edge) j, j + w.length < n →
      PowerSeries.coeff j (coeff (R:=Base K) v w x) = 0 := by
  change (∀ v w, coeff (R:=Base K) v w x ∈ ideal K ^ (n-w.length)) ↔ _
  simp only [coeff_test]
  exact forall_congr' fun _ => forall_congr' fun w => forall_congr' fun j =>
    imp_congr_left (by omega)

def approach (x : ℕ → P K) : P K :=
  ⟨fun v w => PowerSeries.mk fun j => PowerSeries.coeff j
    (coeff (R:=Base K) v w (x (j+w.length+1))),by
    intro v w h
    apply PowerSeries.ext
    intro j
    rw [PowerSeries.coeff_mk,coeff_zero _ _ _ h,map_zero]⟩

theorem complete_paths : Complete (F K) := by
  intro x step
  refine ⟨approach x,fun n => (F_iff _ _).mpr ?_⟩
  intro v w j h
  rw [map_sub,map_sub]
  have e : PowerSeries.coeff j (coeff (R:=Base K) v w (approach x)) =
      PowerSeries.coeff j (coeff (R:=Base K) v w (x (j+w.length+1))) := PowerSeries.coeff_mk j
        (fun a => PowerSeries.coeff a (coeff (R:=Base K) v w (x (a+w.length+1))))
  rw [e,sub_eq_zero,eq_comm,← sub_eq_zero,← map_sub,← map_sub]
  exact (F_iff _ _).mp (stable F_anti step (show j+w.length+1 ≤ n by omega)) v w j
    (Nat.lt_succ_self _)

theorem complete_quotient (b : Weyl.Vec (Base K)) : Complete (cut (ideal K) b) :=
  of_surj complete_paths (π (ideal K) b).toLinearMap (surj _ _) (fun _ => rfl)


end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
