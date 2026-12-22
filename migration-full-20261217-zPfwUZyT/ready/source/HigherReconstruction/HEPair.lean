import HigherReconstruction.FDWeak
import HigherReconstruction.HAMod

/-!
# Exact principal cuts and the two remaining regular elements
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



open Cech.Time
open scoped Classical
variable {x y t : R}

/-- The map itself is part of the statement, with no choice of splitting. -/
structure Principal (t : R) (q : M →ₗ[R] N) : Prop where
  onto : Function.Surjective q
  ker : ∀ a, q a = 0 ↔ ∃ b, t • b = a

theorem principal (t : R) (M : Type u) [AddCommGroup M] [Module R M] :
    Principal t (reduce t M) := ⟨onto t M,fun a => Cech.Time.zero _ a⟩

theorem one_part (a : M) : a ∈ part [t] M ↔ ∃ b, t • b = a := by
  simp only [cons,nil,exists_eq_left,zero_add]

theorem regular_head (h : Weak M [y,x,t]) : Cech.Time.Regular t M := by
  intro a b e
  apply sub_eq_zero.mp
  apply (nil _).mp (h.1.1.2 _ ((nil _).mpr ?_))
  rwa [smul_sub,sub_eq_zero]

structure Pair (x y : R) (N : Type u) [AddCommGroup N] [Module R N] : Prop where
  first : Cech.Time.Regular x N
  second : ∀ a b : N, y • a = x • b → ∃ v, x • v = a

variable {q : M →ₗ[R] N}

theorem Principal.regular (u : Principal t q) (h : Weak M [y,x,t]) : Pair x y N := by
  constructor
  · intro a b e
    obtain ⟨c,hc⟩ := u.onto (a-b)
    have hz : x • c ∈ part [t] M := by
      rw [one_part,←u.ker,map_smul,hc,smul_sub]
      exact sub_eq_zero.mpr e
    exact sub_eq_zero.mp (hc.symm.trans ((u.ker _).mpr ((one_part c).mp (h.1.2 c hz))))
  · intro a b e
    obtain ⟨a,rfl⟩ := u.onto a
    obtain ⟨b,rfl⟩ := u.onto b
    have hz : y • a - x • b ∈ part [t] M := by
      rw [one_part,←u.ker,map_sub,map_smul,map_smul,e,sub_self]
    obtain ⟨m,hm,n,hn⟩ := (cons x [t] a).mp (h.2 a ((cons x [t] _).mpr
      ⟨_,hz,b,sub_add_cancel _ _⟩))
    have qz := (u.ker _).mpr ((one_part _).mp hm)
    exact ⟨q n,by rw [←hn,map_add,qz,zero_add,map_smul]⟩

#print axioms regular_head
#print axioms Principal.regular

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.FibreLift

