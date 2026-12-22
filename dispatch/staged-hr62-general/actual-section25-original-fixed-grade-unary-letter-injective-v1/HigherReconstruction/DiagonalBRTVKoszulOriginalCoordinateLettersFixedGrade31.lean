import HigherReconstruction.DiagonalBRTVKoszulOriginalCoordinateLetters31

/-! The original finite coordinate sum has a concrete inverse on
one integer fibre of the suspended Sigma J letters. No claim is made
that a single fibre recovers an arbitrary mixed-degree vector. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.BarTriangular
open scoped BigOperators Classical
variable {k I : Type} [Field k] [Fintype I]
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 75000

theorem originalKoszulCoordinateLetters_apply_sameGrade31 (n : ℤ)
    (v : J I n → k) (j : J I n) :
    koszulCoordinateLetters31 n v ⟨n,j⟩ = v j := by
  let ev : Letters k (Sigma (J I)) →ₗ[k] k := Finsupp.lapply ⟨n,j⟩
  change ev (koszulCoordinateLetters31 n v) = v j
  rw [koszulCoordinateLetters31,map_sum]
  calc
    _ = ev (Finsupp.single (⟨n,j⟩ : Sigma (J I)) (v j)) := by
      apply Finset.sum_eq_single j
      · intro i _ hi
        have hn : (⟨n,j⟩ : Sigma (J I)) ≠ ⟨n,i⟩ := by
          intro he
          exact hi (eq_of_heq (Sigma.mk.inj he).2).symm
        change Finsupp.single (⟨n,i⟩ : Sigma (J I)) (v i) ⟨n,j⟩ = 0
        exact Finsupp.single_eq_of_ne hn
      · intro hj
        exact (hj (Finset.mem_univ j)).elim
    _ = _ := by
      change Finsupp.single (⟨n,j⟩ : Sigma (J I)) (v j) ⟨n,j⟩ = v j
      simp only [Finsupp.single_eq_same]

theorem originalKoszulCoordinateLetters_reconstruct_fixedGrade31 (n : ℤ)
    (x : Letters k (Sigma (J I))) (hx : ∀ a ∈ x.support, a.1 = n) :
    koszulCoordinateLetters31 n (fun j : J I n => x ⟨n,j⟩) = x := by
  ext a
  rcases a with ⟨m,j⟩
  by_cases h : m = n
  · subst m
    exact originalKoszulCoordinateLetters_apply_sameGrade31 n (fun l : J I n => x ⟨n,l⟩) j
  · let v : J I n → k := fun l => x ⟨n,l⟩
    have hL : (⟨m,j⟩ : Sigma (J I)) ∉ (koszulCoordinateLetters31 n v).support := by
      intro hm
      exact h (koszulCoordinateLetters_support31 n v _ hm)
    have hR : (⟨m,j⟩ : Sigma (J I)) ∉ x.support := by
      intro hm
      exact h (hx _ hm)
    have hL' : koszulCoordinateLetters31 n v ⟨m,j⟩ = 0 := by
      simpa only [Finsupp.mem_support_iff,not_not] using hL
    have hR' : x ⟨m,j⟩ = 0 := by
      simpa only [Finsupp.mem_support_iff,not_not] using hR
    exact hL'.trans hR'.symm

#print axioms originalKoszulCoordinateLetters_apply_sameGrade31
#print axioms originalKoszulCoordinateLetters_reconstruct_fixedGrade31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
