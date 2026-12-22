import HigherReconstruction.DiagonalSection31CFOriginalA5S2NativeGroundSplitCrossings31
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card

/-! Count inversions of the explicit ordered S₂ ground-row split:
each of the s inner labels crosses exactly ℓ preceding labels.
This treats the actual permutation, independent of any choice of
factorization into cycles. -/
noncomputable section
open scoped BigOperators
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.StarCluster.Index

theorem cf31A5GroundSplitOrder_sign31 (ℓ s : ℕ) :
    Equiv.Perm.sign (cf31A5GroundSplitOrder31 ℓ s) = (-1 : ℤˣ)^(ℓ*s) := by
  classical
  let N := Fin (ℓ+s)
  let σ := cf31A5GroundSplitOrder31 ℓ s
  let F (i : N) := ∏ j ∈ Finset.Ioi i, (if σ i < σ j then (1 : ℤˣ) else -1)
  have hterm (i j : N) (hij : i < j) :
      (if σ i < σ j then (1 : ℤˣ) else -1) =
        if i.val < s ∧ s ≤ j.val then -1 else 1 := by
    have em := cf31A5GroundSplitOrder_crossings31 ℓ s i j hij
    by_cases h : i.val < s ∧ s ≤ j.val
    · rw [if_pos h,if_neg (not_lt_of_ge (em.mpr h).le)]
    · have hlt : σ i < σ j := lt_of_le_of_ne (le_of_not_gt (fun q => h (em.mp q)))
          (fun e => hij.ne (σ.injective e))
      rw [if_neg h,if_pos hlt]
  let T : Finset N := Finset.univ.filter (fun j : N => s ≤ j.val)
  have hT : T.card = ℓ := by
    let f (j : Fin ℓ) : N := Fin.cast (Nat.add_comm s ℓ) (Fin.natAdd s j)
    have hcard : (Finset.univ : Finset (Fin ℓ)).card = T.card := by
      apply Finset.card_bij (fun j _ => f j)
      · intro j _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Nat.le_add_right _ _⟩
      · intro j _ k _ h
        apply Fin.ext
        have e : s+j.val = s+k.val := congrArg (Fin.val : N → ℕ) h
        exact Nat.add_left_cancel e
      · intro j hj
        have h₁ := (Finset.mem_filter.mp hj).2
        have h₂ := j.isLt
        refine ⟨⟨j.val-s,by omega⟩,Finset.mem_univ _,Fin.ext ?_⟩
        change s+(j.val-s) = j.val
        omega
    simpa only [Finset.card_univ,Fintype.card_fin] using hcard.symm
  have lterm (i : N) (hi : i.val < s) : F i = (-1 : ℤˣ)^ℓ := by
    have ht : T ⊆ Finset.Ioi i := by
      intro j hj
      apply Finset.mem_Ioi.mpr
      have h := (Finset.mem_filter.mp hj).2
      exact Fin.lt_iff_val_lt_val.mpr (lt_of_lt_of_le hi h)
    let g (j : N) : ℤˣ := if s ≤ j.val then -1 else 1
    calc
      F i = ∏ j ∈ Finset.Ioi i, g j := by
        apply Finset.prod_congr rfl
        intro j hj
        exact (hterm i j (Finset.mem_Ioi.mp hj)).trans (by simp only [hi,true_and,g])
      _ = ∏ j ∈ T, g j := by
        symm
        apply Finset.prod_subset ht
        intro j _ hn
        have e : ¬ s ≤ j.val := fun h => hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
        exact if_neg e
      _ = (-1 : ℤˣ)^ℓ := by
        calc
          _ = ∏ _j ∈ T, (-1 : ℤˣ) := Finset.prod_congr rfl (fun j hj => if_pos (Finset.mem_filter.mp hj).2)
          _ = _ := by rw [Finset.prod_const,hT]
  have rterm (i : N) (hi : ¬ i.val < s) : F i = 1 := by
    apply Finset.prod_eq_one
    intro j hj
    exact (hterm i j (Finset.mem_Ioi.mp hj)).trans (if_neg (fun h => hi h.1))
  calc
    _ = ∏ i : N, F i := Equiv.Perm.sign_eq_prod_prod_Ioi σ
    _ = ∏ i : Fin (s+ℓ), F (Fin.cast (Nat.add_comm s ℓ) i) :=
      (Fin.prod_congr' F (Nat.add_comm s ℓ)).symm
    _ = (∏ i : Fin s, F (Fin.cast (Nat.add_comm s ℓ) (Fin.castAdd ℓ i))) *
         ∏ i : Fin ℓ, F (Fin.cast (Nat.add_comm s ℓ) (Fin.natAdd s i)) :=
      Fin.prod_univ_add _
    _ = (∏ _i : Fin s, (-1 : ℤˣ)^ℓ) * ∏ _i : Fin ℓ, (1 : ℤˣ) := by
      congr 1
      · exact Finset.prod_congr rfl (fun i _ => lterm _ i.isLt)
      · exact Finset.prod_congr rfl (fun i _ => rterm _ (Nat.not_lt.mpr (Nat.le_add_right _ _)))
    _ = _ := by simp [← pow_mul]

#print axioms cf31A5GroundSplitOrder_sign31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.StarCluster.Index
end
