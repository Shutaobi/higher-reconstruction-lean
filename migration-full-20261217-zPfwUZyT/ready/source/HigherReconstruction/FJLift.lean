import HigherReconstruction.FJQuotient

/-!
# Regular parameter systems lift across the cut
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition.Periodic
open IsLocalRing
open scoped Classical
universe u

variable {S R M Y : Type u} [CommRing S] [CommRing R] [Algebra S R]
  [AddCommGroup M] [Module S M] [AddCommGroup Y] [Module S Y]
  [Module R Y] [IsScalarTower S R Y] {n : ℕ}


namespace Hyp
open Depth
variable (h : Hyp S R)
include h

theorem lift_system (l : List R) (r : Weak R l) :
    ∃ s : List S, s.length = l.length + 1 ∧ Weak S s ∧
      ∀ y : S, y ∈ part s S ↔ algebraMap S R y ∈ part l R := by
  induction l with
  | nil =>
    refine ⟨[h.w],rfl,⟨trivial,fun y hy => ?_⟩,fun y => ?_⟩
    · rw [Depth.nil] at hy ⊢
      exact h.reg (hy.trans (mul_zero _).symm)
    · rw [Depth.cons,Depth.nil,h.zero]
      constructor
      · rintro ⟨z,hz,u,rfl⟩
        rw [Depth.nil] at hz
        exact ⟨u,by rw [hz,zero_add,smul_eq_mul]⟩
      · rintro ⟨u,rfl⟩
        exact ⟨0,(Depth.nil _).mpr rfl,u,zero_add _⟩
  | cons x l ih =>
    rw [Weak] at r
    obtain ⟨s,hL,hr,hm⟩ := ih r.1
    obtain ⟨a,rfl⟩ := h.onto x
    refine ⟨a::s,by rw [List.length_cons,hL,List.length_cons],⟨hr,fun y hy => ?_⟩,fun y => ?_⟩
    · rw [hm] at hy ⊢
      rw [smul_eq_mul,map_mul] at hy
      exact r.2 _ hy
    · rw [Depth.cons,Depth.cons]
      constructor
      · rintro ⟨z,hz,u,rfl⟩
        exact ⟨_,(hm _).mp hz,algebraMap S R u,by rw [smul_eq_mul,smul_eq_mul,map_add,map_mul]⟩
      · rintro ⟨z,hz,v,he⟩
        obtain ⟨u,rfl⟩ := h.onto v
        refine ⟨y-a*u,(hm _).mpr ?_,u,sub_add_cancel _ _⟩
        rw [map_sub,map_mul,←he,smul_eq_mul,add_sub_cancel_right]
        exact hz

theorem lift_maximal [IsLocalRing S] [IsLocalRing R]
    (l : List R) (gen : ideal l = maximalIdeal R) (r : Weak R l) :
    ∃ s : List S, s.length = l.length + 1 ∧ ideal s = maximalIdeal S ∧ Weak S s := by
  obtain ⟨s,hL,hs,he⟩ := h.lift_system l r
  refine ⟨s,hL,?_,hs⟩
  ext y
  rw [←Depth.scalar,he,Depth.scalar,gen,h.preimage_max]

#print axioms lift_system
#print axioms lift_maximal
end Hyp
end HigherReconstruction.FiniteQuotient.Recognition.Periodic

