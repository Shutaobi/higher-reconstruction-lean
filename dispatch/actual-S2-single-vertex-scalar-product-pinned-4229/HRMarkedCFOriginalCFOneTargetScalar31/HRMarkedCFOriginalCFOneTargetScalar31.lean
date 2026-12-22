import HigherReconstruction.HRMarkedCFOriginalCFOneTargetProd31

/-! Extract the scalar of a single vertex from the ordered product
without reordering any noncommuting factors. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
open scoped Classical
variable {k V A : Type} [Field k] [DecidableEq V] [Ring A] [Algebra k A]

theorem cfOrderedProduct_oneTargetScalar31
    (x : V → A) (t : V) (s : k) (z : A) (vs : List V)
    (nodup : vs.Nodup) (mem : t ∈ vs) :
    (vs.map (fun v => if v=t then s • z else x v)).prod =
      s • (vs.map (fun v => if v=t then z else x v)).prod := by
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
      rw [List.map_cons,List.prod_cons,if_pos rfl,drop,
        List.map_cons,List.prod_cons,if_pos rfl,drop,smul_mul_assoc]
    · have hmem : t ∈ vs := (List.mem_cons.mp mem).resolve_left (Ne.symm hv)
      rw [List.map_cons,List.prod_cons,if_neg hv,ih ht hmem,
        List.map_cons,List.prod_cons,if_neg hv,mul_smul_comm]

#print axioms cfOrderedProduct_oneTargetScalar31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
