import D5GeoKMResidualHeadEvalOnly
import Mathlib.Tactic.FinCases

/-! The five literal ordered K–M pivot denominator patterns cover any
field-valued point of the four homogeneous factors where the actual
head-factor incidences hold. This proves only the denominator step:
incidence on the original scheme-theoretic graph and its affine
identifications are separate. In particular the old product need not be a unit. -/
noncomputable section

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap
universe u v
variable {K : Type u} [Field K] {F : Type v} [Field F]

/-- Here k is the number of initial factors using U rather than V.
For k=3 the denominators are exactly U₁,U₂,U₃,V₄. -/
def OnResidualPivot (U V : Fin 4 → F) (k : Fin 5) : Prop :=
  (∀ j : Fin 4, j.val < k.val → U j ≠ 0) ∧
  (∀ j : Fin 4, k.val ≤ j.val → V j ≠ 0)

theorem ordered_homogeneous_five_pivot_point_cover
    (l : Fin 5 → F) (U V : Fin 4 → F)
    (homogeneous : ∀ j, U j ≠ 0 ∨ V j ≠ 0)
    (incidence : ∀ j : Fin 3,
      V j.castSucc * U j.succ = l j.succ.castSucc * U j.castSucc * V j.succ) :
    ∃ k : Fin 5, OnResidualPivot U V k := by
  have nz (j : Fin 4) (h : U j = 0) : V j ≠ 0 :=
    (homogeneous j).resolve_left (fun hn => hn h)
  have next_zero (j : Fin 3) (h : U j.castSucc = 0) : U j.succ = 0 := by
    have he : V j.castSucc * U j.succ = 0 := by
      rw [incidence j, h, mul_zero, zero_mul]
    exact (mul_eq_zero.mp he).resolve_left (nz j.castSucc h)
  by_cases h0 : U 0 = 0
  · have h1 : U 1 = 0 := next_zero 0 h0
    have h2 : U 2 = 0 := next_zero 1 h1
    have h3 : U 3 = 0 := next_zero 2 h2
    have b0 := nz 0 h0
    have b1 := nz 1 h1
    have b2 := nz 2 h2
    have b3 := nz 3 h3
    refine ⟨0, ⟨?_, ?_⟩⟩
    · intro j hj
      exact (Nat.not_lt_zero j.val hj).elim
    · intro j _
      fin_cases j <;> assumption
  · by_cases h1 : U 1 = 0
    · have h2 : U 2 = 0 := next_zero 1 h1
      have h3 : U 3 = 0 := next_zero 2 h2
      have b1 := nz 1 h1
      have b2 := nz 2 h2
      have b3 := nz 3 h3
      refine ⟨1, ⟨?_, ?_⟩⟩
      · intro j hj
         fin_cases j
         · exact h0
         · exact False.elim (Nat.lt_irrefl 1 hj)
         · exact False.elim ((by decide : ¬ (2 : ℕ) < 1) hj)
         · exact False.elim ((by decide : ¬ (3 : ℕ) < 1) hj)
      · intro j hj
         fin_cases j
         · exact False.elim ((by decide : ¬ (1 : ℕ) ≤ 0) hj)
         · exact b1
         · exact b2
         · exact b3
    · by_cases h2 : U 2 = 0
      · have h3 : U 3 = 0 := next_zero 2 h2
        have b2 := nz 2 h2
        have b3 := nz 3 h3
        refine ⟨2, ⟨?_, ?_⟩⟩
        · intro j hj
           fin_cases j
           · exact h0
           · exact h1
           · exact False.elim (Nat.lt_irrefl 2 hj)
           · exact False.elim ((by decide : ¬ (3 : ℕ) < 2) hj)
        · intro j hj
           fin_cases j
           · exact False.elim ((by decide : ¬ (2 : ℕ) ≤ 0) hj)
           · exact False.elim ((by decide : ¬ (2 : ℕ) ≤ 1) hj)
           · exact b2
           · exact b3
      · by_cases h3 : U 3 = 0
        · have b3 := nz 3 h3
          refine ⟨3, ⟨?_, ?_⟩⟩
          · intro j hj
             fin_cases j
             · exact h0
             · exact h1
             · exact h2
             · exact False.elim (Nat.lt_irrefl 3 hj)
          · intro j hj
             fin_cases j
             · exact False.elim ((by decide : ¬ (3 : ℕ) ≤ 0) hj)
             · exact False.elim ((by decide : ¬ (3 : ℕ) ≤ 1) hj)
             · exact False.elim ((by decide : ¬ (3 : ℕ) ≤ 2) hj)
             · exact b3
        · refine ⟨4, ⟨?_, ?_⟩⟩
          · intro j _
            fin_cases j <;> assumption
          · intro j hj
            have hj' := j.isLt
            omega

theorem actual_residual_five_pivot_point_cover
    (c : K) (i : {z : K // z ^ 2 = -1}) (point : VChart c i →+* F)
    (U V : Fin 4 → F)
    (homogeneous : ∀ j, U j ≠ 0 ∨ V j ≠ 0)
    (incidence : ∀ j : Fin 3,
      V j.castSucc * U j.succ =
        point (headFactor c i j.succ.castSucc) * U j.castSucc * V j.succ) :
    ∃ k : Fin 5, OnResidualPivot U V k :=
  ordered_homogeneous_five_pivot_point_cover (fun j => point (headFactor c i j)) U V
    homogeneous incidence

#print axioms ordered_homogeneous_five_pivot_point_cover
#print axioms actual_residual_five_pivot_point_cover

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap
end
