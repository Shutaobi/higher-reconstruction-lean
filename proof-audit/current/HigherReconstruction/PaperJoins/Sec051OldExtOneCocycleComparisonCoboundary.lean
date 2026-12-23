import HigherReconstruction.PaperJoins.Sec051ActualExtStageRepresentativeFractions

/-!
If C is a comparison of resolutions Pₘ → Pₙ lifting Z/Jᵐ → Z/Jⁿ,
the two resulting positive degree-one cocycles differ by the boundary
of the *actual discrepancy of the two chosen lifts in degree zero*.
There is no assumption that P₀ = Z or that C₀ is the identity.
-/
set_option autoImplicit false
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CechSupport.Loc.ExtStage
universe u

theorem actualExtOneComparisonCoboundary51
    {Z M₀ M₁ N₀ N₁ V V' : Type u} [CommRing Z]
    [AddCommGroup M₀] [Module Z M₀] [AddCommGroup M₁] [Module Z M₁]
    [AddCommGroup N₀] [Module Z N₀] [AddCommGroup N₁] [Module Z N₁]
    [AddCommGroup V] [Module Z V] [AddCommGroup V'] [Module Z V']
    (J : Ideal Z) {n m : ℕ} (hnm : n ≤ m)
    (sₘ : M₀ →ₗ[Z] Z) (sₙ : N₀ →ₗ[Z] Z)
    (dₘ : M₁ →ₗ[Z] M₀) (dₙ : N₁ →ₗ[Z] N₀)
    (C₀ : M₀ →ₗ[Z] N₀) (C₁ : M₁ →ₗ[Z] N₁)
    (chain : ∀ x, dₙ (C₁ x) = C₀ (dₘ x))
    (zm : ∀ x, sₘ (dₘ x) ∈ J^m) (zn : ∀ x, sₙ (dₙ x) ∈ J^n)
    (agrees : ∀ x, (J^n).mkQ (sₙ (C₀ x)) = (J^n).mkQ (sₘ x))
    (u : ↥(J^n) →ₗ[Z] V) (T : V →ₗ[Z] V') :
    ∃ h : M₀ →ₗ[Z] V', ∀ x : M₁,
      T (u ⟨sₙ (dₙ (C₁ x)), zn _⟩) -
        T (u ((Submodule.inclusion (Ideal.pow_le_pow_right (I:=J) hnm))
          ⟨sₘ (dₘ x), zm x⟩)) = h (dₘ x) := by
  let c : M₀ →ₗ[Z] ↥(J^n) :=
    ((sₙ.comp C₀) - sₘ).codRestrict (J^n) (fun x =>
      (Submodule.Quotient.eq (J^n) (x := sₙ (C₀ x)) (y := sₘ x)).mp (agrees x))
  refine ⟨T.comp (u.comp c), ?_⟩
  intro x
  change _ = T (u (c (dₘ x)))
  rw [← T.map_sub, ← u.map_sub]
  apply congrArg (fun z : ↥(J^n) => T (u z))
  apply Subtype.ext
  change sₙ (dₙ (C₁ x)) - sₘ (dₘ x) = sₙ (C₀ (dₘ x)) - sₘ (dₘ x)
  rw [chain x]

#print axioms actualExtOneComparisonCoboundary51
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CechSupport.Loc.ExtStage
