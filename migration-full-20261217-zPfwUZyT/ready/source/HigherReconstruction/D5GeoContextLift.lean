import HigherReconstruction.D5GeoPrefixError

/-!
# Matching the five minimal relation generators

Matching leading parameters gives equal degree-two moment terms.
Combined with descent, this identifies each generator modulo the
positive relation contexts. We do not assume generation by the images.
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


theorem equal_defect {a b : Weyl.Vec (Base K)} {β : Weyl.Vec K}
    (h : HasLeading a β) (g : HasLeading b β) :
    defect a - defect b ∈ L K 3 := by
  have d (i : V) : b i - a i ∈ ideal K ^ 3 := by
    simpa only [sub_sub_sub_cancel_right] using (ideal K ^ 3).sub_mem (g i) (h i)
  have z (i : V) : Weyl.momentE b i - Weyl.momentE a i ∈ ideal K ^ 3 := by
    have t (v w : V) : b v - b w - (a v - a w) ∈ ideal K ^ 3 := by
      rw [sub_sub_sub_comm]; exact (ideal K ^ 3).sub_mem (d v) (d w)
    have u : b 3 + b 4 - (a 3 + a 4) ∈ ideal K ^ 3 := by
      rw [add_sub_add_comm]; exact (ideal K ^ 3).add_mem (d 3) (d 4)
    fin_cases i
    · exact t 0 1
    · exact t 1 2
    · exact t 2 3
    · exact t 3 4
    · exact u
  rw [defect,defect,sub_sub_sub_cancel_left]
  intro v w
  cases w with
  | nil => rw [map_sub,read_vertex,read_vertex];exact z v
  | cons => simp [diag,coeff_e]

namespace Change
variable {C : Change K} {a b : Weyl.Vec (Base K)} {N n : ℕ}

structure Compatible (C : Change K) (a b : Weyl.Vec (Base K)) : Prop where
  center : C.Central b
  kills : C.evaluate b center (defect a) = 0
  source : ∀ i, a i ∈ ideal K ^ 2
  target : ∀ i, b i ∈ ideal K ^ 2
  same : defect a - defect b ∈ L K 3

theorem Compatible.relation (g : C.Compatible a b) (hN : 3 ≤ N) :
    C.action (defect a) - defect b ∈ context b N 1 := by
  apply high_context g.target hN
  · apply original
    refine Submodule.sub_mem _ ?_ (le_closed _ _ (mem_rel _))
    exact (vanish _ _ _).mp g.kills
  simpa only [sub_add_sub_cancel] using (L K 3).add_mem
    (C.triangular (n:=2) (defect_high a g.source)) g.same

theorem points_right (C : Change K) (p : P K) (f : V → K) :
    C.action (p*points K f) = C.action p * points K f := by
  change C.action (p*liftPoints f) = C.action p * liftPoints f
  simp only [liftPoints,Finset.mul_sum,map_sum,mul_smul_comm,action_smul,action_right]

def Lift (C : Change K) (a b : Weyl.Vec (Base K)) (N n : ℕ) (y : P K) : Prop :=
  ∃ p ∈ closed (ideal K) a, p ∈ L K (n+2) ∧ C.action p - y ∈ context b N (n+1)

theorem trivial_lift {y : P K} (h : y ∈ L K N) : C.Lift a b N n y :=
  ⟨0,Submodule.zero_mem _,Submodule.zero_mem _,by
    rw [map_zero,zero_sub];exact Submodule.neg_mem _ (contained h)⟩

theorem Lift.add {y z : P K} (u : C.Lift a b N n y) (v : C.Lift a b N n z) :
    C.Lift a b N n (y+z) := by
  obtain ⟨p,hp,op,ep⟩ := u
  obtain ⟨q,hq,oq,eq⟩ := v
  exact ⟨p+q,Submodule.add_mem _ hp hq,Submodule.add_mem _ op oq,by
    rw [map_add,add_sub_add_comm];exact Submodule.add_mem _ ep eq⟩

theorem Lift.sum {ι : Type*} (f : ι → P K) (s : Finset ι) (h : ∀ i, C.Lift a b N n (f i)) :
    C.Lift a b N n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty];exact trivial_lift (Submodule.zero_mem _)
  | insert i t hi ih => rw [Finset.sum_insert hi];exact (h i).add ih

theorem Compatible.initial (g : C.Compatible a b) (hN : 3 ≤ N)
    {y : P K} (hy : y ∈ context b N 0) : C.Lift a b N 0 y := by
  obtain ⟨f,hf⟩ := first_layer hy
  let p := defect a * points K f
  refine ⟨p,(closed (ideal K) a).mul_mem_right _ (le_closed _ _ (mem_rel _)),
    (L K 2).mul_mem_right _ (defect_high a g.source),?_⟩
  have h := (context b N 1).mul_mem_right (points K f) (g.relation hN)
  rw [sub_mul,← (point_defect _ _).eq] at h
  rw [show p=defect a*points K f from rfl,points_right]
  simpa only [sub_sub_sub_cancel_right] using (context b N 1).sub_mem h hf

end Change

end Ordered

end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
