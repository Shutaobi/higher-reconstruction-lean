import HigherReconstruction.HHAngularCFRun

/-! A sum placed in one actual exterior-Laurent factor distributes
through the ordered product. Both the prefix and tail keep their
original order. This is intentionally not a commutative product. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.OrderingSign
open scoped BigOperators

theorem cfOrderedProduct_oneTargetSum31 {V J A : Type} [DecidableEq V] [Ring A]
    (x : V → A) (t : V) (s : Finset J) (z : J → A) (vs : List V)
    (nodup : vs.Nodup) (mem : t ∈ vs) :
    (vs.map (fun v => if v=t then ∑ j ∈ s, z j else x v)).prod =
      ∑ j ∈ s, (vs.map (fun v => if v=t then z j else x v)).prod := by
  induction vs with
  | nil => cases mem
  | cons v vs ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp nodup
    by_cases hv : v=t
    · subst v
      have drop (a : A) :
          (vs.map (fun v => if v=t then a else x v)).prod = (vs.map x).prod := by
        apply congrArg List.prod
        apply List.map_congr_left
        intro v hm
        have he : v ≠ t := by
          intro e
          apply hn
          exact e ▸ hm
        exact if_neg he
      rw [List.map_cons,List.prod_cons,if_pos rfl,drop,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [List.map_cons,List.prod_cons,if_pos rfl,drop]
    · have hmem : t ∈ vs := (List.mem_cons.mp mem).resolve_left (Ne.symm hv)
      rw [List.map_cons,List.prod_cons,if_neg hv,ih ht hmem,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [List.map_cons,List.prod_cons,if_neg hv]

#print axioms cfOrderedProduct_oneTargetSum31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.OrderingSign
