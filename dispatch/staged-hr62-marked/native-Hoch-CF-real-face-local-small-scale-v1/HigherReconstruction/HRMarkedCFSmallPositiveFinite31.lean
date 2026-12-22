import HigherReconstruction.DiagonalAngularFaceStarDomain

/-! A common small positive scale for finitely many genuinely
strict affine inequalities. This proof works over the same ordered
field as the configuration chart; no approximation or compactness. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open scoped Classical
universe z u
variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 130000

theorem cfPositiveAffineInterval31 (a b t : K) (ht : 0 < t)
    (h : t < a / (|b|+1)) : 0 < a+t*b := by
  have hd : 0 < |b|+1 := add_pos_of_nonneg_of_pos (abs_nonneg b) zero_lt_one
  have h₁ : t*(|b|+1) < a := (lt_div_iff₀ hd).mp h
  have h₂ : t*|b| ≤ t*(|b|+1) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) ht.le
  have h₃ := mul_le_mul_of_nonneg_left (neg_abs_le b) ht.le
  rw [mul_neg] at h₃
  linarith only [h₁,h₂,h₃]

theorem cfFinitePositiveAffineScales31 {J : Type u} [Fintype J] (a b : J → K)
    (ha : ∀ j, 0 < a j) :
    ∃ δ : K, 0 < δ ∧ ∀ t, 0 < t → t < δ → ∀ j, 0 < a j+t*b j := by
  classical
  have finiteStep (s : Finset J) :
      ∃ δ : K, 0 < δ ∧ ∀ t, 0 < t → t < δ → ∀ j ∈ s, 0 < a j+t*b j := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨1,zero_lt_one,fun _ _ _ j hj => (Finset.notMem_empty j hj).elim⟩
    | @insert i s _hi ih =>
      obtain ⟨d,hd,hstep⟩ := ih
      let e := a i / (|b i|+1)
      have he : 0 < e := div_pos (ha i) (add_pos_of_nonneg_of_pos (abs_nonneg (b i)) zero_lt_one)
      refine ⟨min d e,lt_min hd he,?_⟩
      intro t ht hsmall j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact cfPositiveAffineInterval31 _ _ _ ht (lt_of_lt_of_le hsmall (min_le_right d e))
      · exact hstep t ht (lt_of_lt_of_le hsmall (min_le_left d e)) j hj
  obtain ⟨d,hd,hstep⟩ := finiteStep Finset.univ
  exact ⟨d,hd,fun t ht hsmall j => hstep t ht hsmall j (Finset.mem_univ j)⟩

#print axioms cfPositiveAffineInterval31
#print axioms cfFinitePositiveAffineScales31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
