import HigherReconstruction.PeifferLiteralBKSSameUnitPairedCore31

/-! Transport the same given epsilon and f along equal signed cochains.
Work on the actual LocalMap interface before substituting the chosen charts. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Parameter.LocalMap
universe u
variable {k A B R S : Type u} [Field k]
  [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  [Ring R] [Algebra (O k) R] [Algebra k R] [IsScalarTower k (O k) R]
  [Ring S] [Algebra (O k) S] [Algebra k S] [IsScalarTower k (O k) S]
  {P : Parameter k A R} {Q : Parameter k B S} {φ : A ≃ₐ[k] B}
  (L : LocalMap P Q φ)

theorem literalFullCubic_sameUnitEquation_relabel31
    (raw₁ : P.actions.cycles) (raw₂ : Q.actions.cycles)
    {old₁ g₁ : P.actions.cycles} {old₂ g₂ : Q.actions.cycles}
    (h₁ : g₁ = old₁) (h₂ : g₂ = old₂)
    (h : ∃ (ε : (Subring.center S)ˣ) (f : B → B → Omega k S),
      L.change.Equation raw₁ raw₂ ε f ∧
        L.change.Equation old₁ old₂ ε (fun a b => -f a b)) :
    ∃ (ε : (Subring.center S)ˣ) (f : B → B → Omega k S),
      L.change.Equation raw₁ raw₂ ε f ∧
        L.change.Equation g₁ g₂ ε (fun a b => -f a b) := by
  rw [h₁, h₂]
  exact h

#print axioms literalFullCubic_sameUnitEquation_relabel31
end HigherReconstruction.ResidueDual.Parameter.LocalMap
