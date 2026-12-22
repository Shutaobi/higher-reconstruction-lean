import HigherReconstruction.PeifferLiteralFixedSameChoicePairedD2Core

/-! Exact paired fraction read on a fixed coefficient chart for the
same normalized arity-three equation; the central unit is not reselected. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Parameter.LocalMap
universe u
variable {k A B R S : Type u} [Field k]
  [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  [Ring R] [Algebra (O k) R] [Algebra k R] [IsScalarTower k (O k) R]
  [Ring S] [Algebra (O k) S] [Algebra k S] [IsScalarTower k (O k) S]
  {P : Parameter k A R} {Q : Parameter k B S} {φ : A ≃ₐ[k] B}
  (L : LocalMap P Q φ)

theorem literalSignedBKS_pairedD2_ofSameEquation31
    (g₁ : P.actions.cycles) (g₂ : Q.actions.cycles)
    (ε : (Subring.center S)ˣ) (f : B → B → Omega k S)
    (h : L.change.Equation g₁ g₂ ε f)
    (z₁ : ℕ → A → Principal k R) (z₂ : ℕ → A → Principal k S)
    (hz : ∀ n x, L.loc (z₁ n x) = z₂ n x) :
    ∀ (a b c : B) (n : ℕ) (x : A),
      L.NativeSameChoiceD2At g₁ g₂ ε f a b c (z₁ n x) (z₂ n x) := by
  intro a b c n x
  exact L.pairedD2_eval g₁ g₂ ε f h a b c (z₁ n x) (z₂ n x) (hz n x)

#print axioms literalSignedBKS_pairedD2_ofSameEquation31
end HigherReconstruction.ResidueDual.Parameter.LocalMap
end
