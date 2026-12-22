import HigherReconstruction.PeifferLiteralBKSExactPairedRead31

/-! The two equations already use a single unit and signed correction;
carry that very pair through every actual fraction point. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Parameter.LocalMap
universe u
variable {k A B R S : Type u} [Field k]
  [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  [Ring R] [Algebra (O k) R] [Algebra k R] [IsScalarTower k (O k) R]
  [Ring S] [Algebra (O k) S] [Algebra k S] [IsScalarTower k (O k) S]
  {P : Parameter k A R} {Q : Parameter k B S} {φ : A ≃ₐ[k] B}
  (L : LocalMap P Q φ)

theorem literalBKS_sameUnitPairedRead31
    (raw₁ g₁ : P.actions.cycles) (raw₂ g₂ : Q.actions.cycles)
    (h : ∃ (ε : (Subring.center S)ˣ) (f : B → B → Omega k S),
      L.change.Equation raw₁ raw₂ ε f ∧
        L.change.Equation g₁ g₂ ε (fun a b => -f a b))
    (z₁ : ℕ → A → Principal k R) (z₂ : ℕ → A → Principal k S)
    (hz : ∀ n x, L.loc (z₁ n x) = z₂ n x) :
    ∃ (ε : (Subring.center S)ˣ) (f : B → B → Omega k S),
      L.change.Equation raw₁ raw₂ ε f ∧
      L.change.Equation g₁ g₂ ε (fun a b => -f a b) ∧
      ∀ (a b c : B) (n : ℕ) (x : A),
        L.NativeSameChoiceD2At g₁ g₂ ε (fun a b => -f a b) a b c (z₁ n x) (z₂ n x) := by
  obtain ⟨ε,f,hraw,hsigned⟩ := h
  exact ⟨ε,f,hraw,hsigned,L.literalSignedBKS_pairedD2_ofSameEquation31
    g₁ g₂ ε (fun a b => -f a b) hsigned z₁ z₂ hz⟩

#print axioms literalBKS_sameUnitPairedRead31
end HigherReconstruction.ResidueDual.Parameter.LocalMap
end
