import HigherReconstruction.D5GeoOrderedTriangular

/-!
# Multiplicativity after imposing the destination relations

The sole extra input for multiplication is centrality of the new
parameter in the target. No implicit claim of multiplicativity on the
free central-time algebra is made.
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


abbrev toA (b : Weyl.Vec (Base K)) := π (ideal K) b

namespace Change
variable (C : Change K) (b : Weyl.Vec (Base K))

def Central : Prop := ∀ z : Space b, z * toA b C.T = toA b C.T * z

def act : P K →+ Space b := (toA b).toRingHom.toAddMonoidHom.comp C.action

theorem act_apply (p : P K) : C.act b p = toA b (C.action p) := rfl

theorem act_letter (p : P K) (j : Edge) :
    C.act b (p*arrow j) = C.act b p * toA b (C.U j) := by
  rw [act_apply,action_right_arrow,map_mul,act_apply]

theorem act_time (p : P K) :
    C.act b (τ K*p) = toA b C.T * C.act b p := by
  rw [act_apply,action_scalar_left,map_mul,act_apply]

theorem act_smul (k : K) (p : P K) :
    C.act b (PowerSeries.C k • p) = PowerSeries.C k • C.act b p := by
  rw [act_apply,action_smul,map_smul,act_apply]

def deviation (p : P K) : P K →+ Space b where
  toFun q := C.act b (p*q) - C.act b p * C.act b q
  map_zero' := by simp
  map_add' x y := by simp only [mul_add,map_add,add_sub_add_comm]

theorem deviation_apply (p q : P K) :
    C.deviation b p q = C.act b (p*q)- C.act b p*C.act b q := rfl

theorem deviation_head (p q : P K) : C.deviation b p (head q) = 0 := by
  have h (v : V) (k : K) : C.deviation b p (PowerSeries.C k • e v) = 0 := by
    rw [deviation_apply,mul_smul_comm,act_smul,act_smul,mul_smul_comm,
      act_apply,action_right,map_mul,act_apply,act_apply,action_vertex,sub_self]
  simp only [head,liftPoints,map_sum,h,Finset.sum_const_zero]

theorem deviation_time (hc : C.Central b) (p q : P K) :
    C.deviation b p (τ K*q) = toA b C.T * C.deviation b p q := by
  rw [deviation_apply,← mul_assoc,right_τ,← left_τ,mul_assoc,act_time,act_time,
    ← mul_assoc (C.act b p),hc,mul_assoc,deviation_apply,mul_sub]

theorem deviation_letter (p q : P K) (j : Edge) :
    C.deviation b p (q*arrow j) = C.deviation b p q * toA b (C.U j) := by
  rw [deviation_apply,← mul_assoc,act_letter,act_letter,← mul_assoc,deviation_apply,sub_mul]

theorem multiplicative (hc : C.Central b) (p q : P K) :
    C.act b (p*q) = C.act b p * C.act b q := by
  apply sub_eq_zero.mp
  change C.deviation b p q = 0
  apply closed_zero
  intro n
  induction n generalizing q with
  | zero => exact in_cut_zero _
  | succ n ih =>
    rw [order_split q,map_add,map_add,map_sum,deviation_head,zero_add,deviation_time C b hc]
    refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ ?_)
    · exact in_cut_prod ((mem_cut _ _ _ _).mpr ⟨_,C.T_small,rfl⟩) (ih _) (Nat.add_comm 1 n)
    intro j _
    rw [deviation_letter]
    exact in_cut_mul (ih _) ((mem_cut _ _ _ _).mpr ⟨_,C.U_small j,rfl⟩)

def evaluate (hc : C.Central b) : P K →+* Space b where
  __ := C.act b
  map_one' := by change toA b (C.action 1) = 1;rw [action_one,map_one]
  map_mul' := C.multiplicative b hc

theorem eval_apply (hc : C.Central b) (p : P K) :
    C.evaluate b hc p = toA b (C.action p) := rfl

end Change

end Ordered

end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
