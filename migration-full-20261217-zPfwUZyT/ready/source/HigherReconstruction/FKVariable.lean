import HigherReconstruction.FJLocus
import HigherReconstruction.FormalCoordinateErasure
import Mathlib.RingTheory.MvPowerSeries.Inverse

/-!
# The list of distinct coordinates is regular by coordinate erasure
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition.Periodic.Series
open IsLocalRing MvPowerSeries
open scoped Classical
universe u v w
variable {k : Type u} [CommRing k] {I : Type v} {J : Type w}



open FormalCoordinateErasure Depth

theorem coordinates (l : List J) :
    ideal (l.map (X : J → MvPowerSeries J k)) = coordinateIdeal l.toFinset := by
  induction l with
  | nil =>
    rw [List.map_nil,ideal,coordinateIdeal,List.toFinset_nil,Finset.coe_empty,Set.image_empty,
      Ideal.span_empty]
  | cons i l ih =>
    rw [List.map_cons,ideal,ih,coordinateIdeal,coordinateIdeal,List.toFinset_cons,
      Finset.coe_insert,Set.image_insert_eq,Ideal.span_insert,sup_comm]

theorem weak_coords (l : List J) (hl : l.Nodup) :
    Weak (MvPowerSeries J k) (l.map (X : J → MvPowerSeries J k)) := by
  induction l with
  | nil => trivial
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons,Weak]
    refine ⟨ih hl.2,fun y hy => ?_⟩
    rw [Depth.scalar,coordinates,←coordinate_erase_kernel,RingHom.mem_ker] at hy ⊢
    rw [smul_eq_mul,map_mul,erase_X,if_neg (mt List.mem_toFinset.mp hl.1)] at hy
    exact coordinate_regular i _ hy

variable {K : Type u} [Field K] [Fintype J]

theorem all_coordinates : coordinateIdeal (R:=K) (Finset.univ : Finset J) =
    maximalIdeal (MvPowerSeries J K) := by
  rw [←coordinate_erase_kernel]
  ext F
  change erase Finset.univ F = 0 ↔ ¬ IsUnit F
  rw [erase,show mask (R:=K) (Finset.univ : Finset J) = 0 from
    funext (fun _ => if_pos (Finset.mem_univ _)),rescale_zero_apply,
    isUnit_iff_constantCoeff,isUnit_iff_ne_zero,not_not]
  exact ⟨fun h => by simpa only [constantCoeff_C,map_zero] using congrArg constantCoeff h,
    fun h => by rw [h,map_zero]⟩

theorem ambient (K : Type u) [Field K] (J : Type w) [Fintype J] :
    Parameters (MvPowerSeries J K) (Fintype.card J) := by
  let l := (Finset.univ : Finset J).toList
  refine ⟨l.map X,?_,?_,weak_coords l (Finset.nodup_toList _)⟩
  · unfold l
    rw [List.length_map,Finset.length_toList,Finset.card_univ]
  · unfold l
    rw [coordinates,Finset.toList_toFinset,all_coordinates]

#print axioms weak_coords
#print axioms ambient
end HigherReconstruction.FiniteQuotient.Recognition.Periodic.Series

