import HigherReconstruction.FDWeak
import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

/-!
# Interchanging consecutive parameters, on the original finite module
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.FibreLift
open FiniteQuotient FiniteQuotient.Recognition.Periodic FiniteQuotient.Recognition.Periodic.Depth
open IsLocalRing
universe u
variable {R M N A B : Type u} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
set_option maxHeartbeats 1700000



variable [IsLocalRing R] [IsNoetherianRing R] [Module.Finite R M]
    {x y t : R} {l : List R}

/-- Swap adjacent elements using Nakayama only on the kernel of the
second element modulo the common earlier cuts. -/
theorem exchange (hx : x ∈ maximalIdeal R) (h : Weak M (y::x::l)) :
    Weak M (x::y::l) := by
  rw [Weak,Weak] at h ⊢
  let U := part l M
  let V := U.comap (LinearMap.lsmul R M y)
  have step (a : M) (ha : y • a ∈ U) : ∃ b ∈ U, ∃ c ∈ V, b + x • c = a := by
    have hv : y • a ∈ part (x::l) M :=
      (cons x l _).mpr ⟨_,ha,0,by rw [smul_zero,add_zero]⟩
    obtain ⟨b,hb,c,eq⟩ := (cons x l _).mp (h.2 a hv)
    refine ⟨b,hb,c,h.1.2 _ ?_,eq⟩
    change x • y • c ∈ U
    have d : x • c = a - b := eq_sub_iff_add_eq.mpr ((add_comm _ _).trans eq)
    rw [smul_comm x,d,smul_sub]
    exact U.sub_mem ha (U.smul_mem y hb)
  have ku : V ≤ U := by
    let W := V.map U.mkQ
    have hw : W ≤ maximalIdeal R • W := by
      intro z hz
      obtain ⟨a,ha,rfl⟩ := Submodule.mem_map.mp hz
      obtain ⟨b,hb,c,hc,eq⟩ := step a ha
      have hb₀ : U.mkQ b = 0 := (Submodule.Quotient.mk_eq_zero U).mpr hb
      rw [←eq,map_add,hb₀,zero_add,map_smul]
      exact Submodule.smul_mem_smul hx (Submodule.mem_map.mpr ⟨c,hc,rfl⟩)
    obtain ⟨r,hr,fix⟩ := Submodule.exists_mem_and_smul_eq_self_of_fg_of_le_smul
      _ W (IsNoetherian.noetherian _) hw
    have hu : IsUnit (1-r) := (isUnit_or_isUnit_one_sub_self r).resolve_left hr
    intro a ha
    have eq : U.mkQ a = 0 := by
      apply hu.smul_bijective.1
      dsimp only
      rw [sub_smul,one_smul,fix _ (Submodule.mem_map.mpr ⟨a,ha,rfl⟩),sub_self,smul_zero]
    exact (Submodule.Quotient.mk_eq_zero U).mp eq
  refine ⟨⟨h.1.1,fun a ha => ku ha⟩,fun a ha => ?_⟩
  obtain ⟨b,hb,c,eq⟩ := (cons y l _).mp ha
  have yc : y • c ∈ part (x::l) M := (cons x l _).mpr ⟨-b,U.neg_mem hb,a,by
    rw [←eq,neg_add_cancel_left]⟩
  obtain ⟨u,hu,v,rfl⟩ := (cons x l _).mp (h.2 _ yc)
  have q : x • (a - y • v) ∈ U := by
    rw [smul_sub,←eq,smul_add,smul_comm y x,←add_assoc,add_sub_cancel_right]
    exact U.add_mem hb (U.smul_mem y hu)
  exact (cons y l _).mpr ⟨_,h.1.2 _ q,v,sub_add_cancel _ _⟩

/-- Lists in Depth.Weak are last-element first. The input order is
x,y,t. The output order is t,x,y. -/
theorem time_first (hx : x ∈ maximalIdeal R) (hy : y ∈ maximalIdeal R)
    (h : Weak M [t,y,x]) : Weak M [y,x,t] := by
  have a := exchange hy h
  rw [Weak] at a ⊢
  refine ⟨exchange hx a.1,?_⟩
  have e : part [x,t] M = part [t,x] M := by simp [part,ideal,sup_comm]
  rw [e]
  exact a.2

#print axioms exchange
#print axioms time_first

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.FibreLift

