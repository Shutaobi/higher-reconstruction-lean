import HigherReconstruction.D5GeoOrderedLetter

/-!
# Ordered substitution is a strictly filtered additive automorphism

Both the forward and inverse directions on paths are proved without
assuming invertibility of any descended homomorphism.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Moment
open CompletedQuotient
open CompletedGinzburg (finish finish_append composable_append)
open CompletedPathProduct (coeffs sumCuts sumCuts_only_first sumCuts_only_last)

namespace Disk
open GenericDoubleRoot Singular
variable {K : Type*} [Field K]

namespace Ordered

namespace Change
variable (C : Change K)

theorem mod_one (p : P K) : C.action p - p ∈ L K 1 := by
  have d : C.action p - head p ∈ L K 1 := by
    rw [unfold_action,add_assoc,add_sub_cancel_left]
    exact Submodule.add_mem _ ((L K 1).mul_mem_right _ C.T_small) (Submodule.sum_mem _
      fun j _ => (L K 1).mul_mem_left _ (C.U_small j))
  have g : p - head p ∈ L K 1 := remove_head _
  simpa only [sub_sub_sub_cancel_right] using (L K 1).sub_mem d g

theorem triangular {n : ℕ} {p : P K} (hp : p ∈ L K n) :
    C.action p-p ∈ L K (n+1) := by
  induction n generalizing p with
  | zero => exact C.mod_one _
  | succ n ih =>
    obtain ⟨r,u,hr,hu,e⟩ := right_split hp
    rw [e,map_add,map_sum,add_sub_add_comm,C.action_scalar_left,
      ← Finset.sum_sub_distrib]
    refine (L K _).add_mem ?_ (Submodule.sum_mem _ ?_)
    · have z := product C.T_small (ih hr)
      rw [Nat.add_comm 1,mul_sub] at z
      have w := product C.delta hr
      rw [Nat.add_comm 2,sub_mul] at w
      simpa only [sub_add_sub_cancel] using (L K (n+2)).add_mem z w
    intro j _
    rw [action_right_arrow]
    have z := product (ih (hu j)) (C.U_small j)
    have w := product (hu j) (C.tangent j)
    rw [sub_mul] at z
    rw [mul_sub] at w
    simpa only [sub_add_sub_cancel] using (L K (n+2)).add_mem z w

theorem filtered {n : ℕ} {p : P K} (hp : p ∈ L K n) : C.action p ∈ L K n := by
  simpa only [sub_add_cancel] using
    (L K n).add_mem (anti (Nat.le_succ n) (C.triangular hp)) hp

theorem reflects {n : ℕ} {p : P K} (h : C.action p ∈ L K n) : p ∈ L K n := by
  induction n with
  | zero => exact anywhere _
  | succ n ih =>
    have d := C.triangular (ih (anti (Nat.le_succ n) h))
    simpa only [sub_sub_cancel] using (L K (n+1)).sub_mem h d

theorem injective : Function.Injective C.action := by
  intro p q h
  apply eq_of_jets
  intro n
  apply C.reflects
  rw [map_sub,h,sub_self]
  exact Submodule.zero_mem _

def partialInverse (y : P K) : ℕ → P K
  | 0 => 0
  | n+1 => partialInverse y n + (y - C.action (partialInverse y n))

theorem partial_high (y : P K) (n : ℕ) : y - C.action (C.partialInverse y n) ∈ L K n := by
  induction n with
  | zero => exact anywhere _
  | succ n ih =>
    rw [partialInverse,map_add,← sub_sub]
    simpa only [neg_sub] using (L K (n+1)).neg_mem (C.triangular ih)

theorem surjective : Function.Surjective C.action := by
  intro y
  have step (n : ℕ) : C.partialInverse y (n+1) - C.partialInverse y n ∈ F K n := by
    rw [partialInverse,add_sub_cancel_left]
    exact C.partial_high y n
  obtain ⟨p,hp⟩ := complete_paths _ step
  refine ⟨p,eq_of_jets _ _ ?_⟩
  intro n
  have d := C.filtered (n:=n) (hp n)
  rw [map_sub] at d
  simpa only [sub_sub_sub_cancel_right] using (L K n).sub_mem d (C.partial_high y n)

theorem bijective : Function.Bijective C.action := ⟨C.injective,C.surjective⟩

end Change

end Ordered

end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
