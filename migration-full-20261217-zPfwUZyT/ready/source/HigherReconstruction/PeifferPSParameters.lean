import HigherReconstruction.FEResult
import HigherReconstruction.PeifferPSNoetherian
import Mathlib.RingTheory.MvPowerSeries.Inverse

/-! # Adding one formal parameter to an actual system of regular parameters -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition.Periodic.Depth
open PowerSeries IsLocalRing
universe u
variable {S : Type u} [CommRing S]

def extendList (l : List S) : List (PowerSeries S) := (l.map C) ++ [X]

theorem extend_part (l : List S) (x : PowerSeries S) :
    x ∈ part (extendList l) (PowerSeries S) ↔ constantCoeff x ∈ part l S := by
  induction l generalizing x with
  | nil =>
    rw [nil]
    change x ∈ part [X] (PowerSeries S) ↔ _
    rw [cons,← X_dvd_iff]
    constructor
    · rintro ⟨u,hu,g,rfl⟩
      rw [(nil _).mp hu,zero_add,smul_eq_mul]
      exact dvd_mul_right _ _
    · rintro ⟨g,rfl⟩
      exact ⟨0,Submodule.zero_mem _,g,zero_add _⟩
  | cons a l ih =>
    change x ∈ part (C a :: extendList l) (PowerSeries S) ↔ _
    rw [cons,cons a]
    constructor
    · rintro ⟨u,hu,v,rfl⟩
      rw [smul_eq_mul,map_add,map_mul,constantCoeff_C]
      exact ⟨_,(ih u).mp hu,_,rfl⟩
    · rintro ⟨u,hu,v,e⟩
      refine ⟨x - C a * C v,(ih _).mpr ?_,C v,sub_add_cancel _ _⟩
      rw [map_sub,map_mul,constantCoeff_C,constantCoeff_C,←e,smul_eq_mul,add_sub_cancel_right]
      exact hu

theorem extend_mem (l : List S) (x : PowerSeries S) :
    x ∈ ideal (extendList l) ↔ constantCoeff x ∈ ideal l := by
  have h := extend_part l x
  rw [scalar,scalar] at h
  exact h

theorem extend_weak (l : List S) (h : Weak S l) :
    Weak (PowerSeries S) (extendList l) := by
  induction l with
  | nil =>
    refine ⟨trivial,fun f hf => ?_⟩
    rw [nil,smul_eq_mul] at hf
    rw [nil]
    exact PowerSeries.X_mul_injective (hf.trans (mul_zero _).symm)
  | cons a l ih =>
    obtain ⟨w,p⟩ := h
    refine ⟨ih w,fun f hf => ?_⟩
    apply (extend_part l f).mpr
    have t := (extend_part l (C a • f)).mp hf
    rw [smul_eq_mul,map_mul,constantCoeff_C] at t
    exact p _ t

theorem local_series (S : Type u) [CommRing S] [IsLocalRing S] : IsLocalRing (PowerSeries S) :=
  inferInstanceAs (IsLocalRing (MvPowerSeries Unit S))

attribute [local instance] local_series

theorem parameters_step [IsLocalRing S] {d : ℕ} (h : Parameters S d) :
    Parameters (PowerSeries S) (d+1) := by
  obtain ⟨l,hl,e,w⟩ := h
  refine ⟨extendList l,by simp [extendList,hl],?_,extend_weak l w⟩
  ext f
  rw [extend_mem,e]
  change ¬ IsUnit (constantCoeff f) ↔ ¬IsUnit f
  exact not_congr ⟨SeriesRing.unit_of_head f,fun h => h.map constantCoeff⟩

theorem parameters_field (k : Type u) [Field k] : Parameters k 0 := by
  refine ⟨[],rfl,?_,trivial⟩
  ext x
  rw [ideal,Submodule.mem_bot]
  change x = 0 ↔ ¬IsUnit x
  rw [isUnit_iff_ne_zero,not_not]

theorem parameters_four (k : Type u) [Field k] :
    Parameters (PowerSeries (PowerSeries (PowerSeries (PowerSeries k)))) (3+1) :=
  parameters_step (parameters_step (parameters_step (parameters_step (parameters_field k))))

#print axioms parameters_step
#print axioms parameters_four
end HigherReconstruction.FiniteQuotient.Recognition.Periodic.Depth

