import HigherReconstruction.NBVdB

/-!
# A minimal presentation implies locality before invoking vertex deletion
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open IsLocalRing ResidueDual.Series Standard
open scoped Classical

open PCDual PCDual.Unbounded PCDual.Ordinary PCDual.Joint PCDual.Handoff
open PCDual.GZ PCDual.GZ.Jacobi CompletedQuotient

variable {k A L : Type} [Field k] [Ring A] [Algebra k A] [Fintype L]

theorem local_min (q : MinPres k L A) : IsLocalRing A := by
  have hz : ∀ x, q.ρ x = 0 → augFree k L x = 0 :=
    fun x h => Van.one.mp ((q.minimal x h).mono (by decide))
  haveI : Nontrivial A := ⟨1,0,fun e => one_ne_zero
    ((map_one (augFree k L)).symm.trans (hz 1 ((map_one q.ρ).trans e)))⟩
  apply IsLocalRing.of_is_unit_or_is_unit_of_add_one
  intro a b eq
  obtain ⟨x,rfl⟩ := q.onto a
  obtain ⟨y,rfl⟩ := q.onto b
  by_cases h : augFree k L x = 0
  · right
    have he := hz (x+y-1) (by rw [map_sub,map_add,map_one,eq,sub_self])
    rw [map_sub,map_add,map_one,h,zero_add,sub_eq_zero] at he
    exact (free_unit (ne_of_eq_of_ne he one_ne_zero)).map q.ρ
  · exact .inl ((free_unit h).map q.ρ)

variable {T M : Type} [CommRing T] [Algebra k T]
  [AddCommGroup M] [Module T M] [Module k M] [IsScalarTower k T M]
  [IsNoetherianRing T] [IsLocalRing T] [Module.Finite T M]
  [IsAdicComplete (maximalIdeal T) T]

set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 300000

theorem model_from_min (q : MinPres k L A)
    (res : Function.Surjective (algebraMap k (T ⧸ maximalIdeal T)))
    (P : FullPresentation M res) (φ : (C T M).A k ≃ₐ[k] A) :
    Extension.Model (Source.dg ((C T M).data k)) := by
  letI := residueFinite res
  obtain ⟨I,J,fin,Q,e,W,B,⟨z⟩,⟨p⟩⟩ := P
  letI := fin
  letI := local_min q
  exact Extension.model_of_local T ((C T M).data k) (scalar_bijective k (C T M)) z p
    ((label ((C T M).data k)).trans φ)

#print axioms local_min
#print axioms model_from_min
end HigherReconstruction.FiniteQuotient.Recognition
