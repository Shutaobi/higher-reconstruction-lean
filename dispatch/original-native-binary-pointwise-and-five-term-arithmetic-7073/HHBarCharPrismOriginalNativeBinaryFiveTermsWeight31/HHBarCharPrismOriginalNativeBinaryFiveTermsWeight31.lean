import HigherReconstruction.HHBarCharMatrixPath

/-! The signed finite summation of the five original native binary
contributions. This is pure finite arithmetic: no choice of cutoff
and no comparison or cocycle premise. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family

open scoped BigOperators

universe u v

theorem originalPrismBinaryFiveTerms_weighted31 {k : Type u} [Field k]
    {A : Type v} [AddCommGroup A] [Module k A]
    (t σ τ : k) (N : ℕ) (L₁ M L₂ F B : ℕ → A) :
    (∑ r ∈ Finset.range N, t ^ r •
      (-(σ • L₁ r) + σ • M r - σ • (τ • L₂ r) + σ • F r - B r)) =
      -(σ • (∑ r ∈ Finset.range N, t ^ r • L₁ r)) +
        σ • (∑ r ∈ Finset.range N, t ^ r • M r) -
        σ • (τ • (∑ r ∈ Finset.range N, t ^ r • L₂ r)) +
        σ • (∑ r ∈ Finset.range N, t ^ r • F r) -
        ∑ r ∈ Finset.range N, t ^ r • B r := by
  have hFactor (s : k) (U : ℕ → A) :
      (∑ r ∈ Finset.range N, t ^ r • (s • U r)) =
        s • (∑ r ∈ Finset.range N, t ^ r • U r) := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl (fun r _ => smul_comm (t ^ r) s (U r))
  have hSecond : (∑ r ∈ Finset.range N, t ^ r • (σ • (τ • L₂ r))) =
      σ • (τ • (∑ r ∈ Finset.range N, t ^ r • L₂ r)) :=
    (hFactor σ (fun r => τ • L₂ r)).trans (congrArg (fun y : A => σ • y) (hFactor τ L₂))
  calc
    _ = -(∑ r ∈ Finset.range N, t ^ r • (σ • L₁ r)) +
        (∑ r ∈ Finset.range N, t ^ r • (σ • M r)) -
        (∑ r ∈ Finset.range N, t ^ r • (σ • (τ • L₂ r))) +
        (∑ r ∈ Finset.range N, t ^ r • (σ • F r)) -
        ∑ r ∈ Finset.range N, t ^ r • B r := by
      simp only [smul_add, smul_sub, smul_neg, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    _ = _ := by rw [hFactor σ L₁, hFactor σ M, hSecond, hFactor σ F]

#print axioms originalPrismBinaryFiveTerms_weighted31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
