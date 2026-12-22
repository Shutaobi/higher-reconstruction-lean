import D5ActualSectionFlatEqualizerDescent
import D5ActualPrincipalCutSectionLocalization
import D5ActualChartFreeRetractSubopen

/-! On the same original affine chart, the same T may be trivial only
on finitely many subordinate principal opens. On a pair overlap use
the actual restriction of the first original local trivialization; no
independently chosen overlap trivialization or global frame is assumed. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u v w
variable {X : Scheme.{u}} {A : CommRingCat.{u}} {I : Type v}

theorem nativeActualCutCover_pair_eq_inter
    (W : X.Opens) (V : I → X.Opens) (p : I × I) :
    nativeActualCoverPair (nativeActualCutCover W V) p = W ⊓ nativeActualCoverPair V p := by
  change (W ⊓ V p.1) ⊓ (W ⊓ V p.2) = W ⊓ (V p.1 ⊓ V p.2)
  apply le_antisymm
  · have h₁ : (W ⊓ V p.1) ⊓ (W ⊓ V p.2) ≤ W ⊓ V p.1 := inf_le_left
    have h₂ : (W ⊓ V p.1) ⊓ (W ⊓ V p.2) ≤ W ⊓ V p.2 := inf_le_right
    exact le_inf (h₁.trans inf_le_left) (le_inf (h₁.trans inf_le_right) (h₂.trans inf_le_right))
  · have hW : W ⊓ (V p.1 ⊓ V p.2) ≤ W := inf_le_left
    have hV : W ⊓ (V p.1 ⊓ V p.2) ≤ V p.1 ⊓ V p.2 := inf_le_right
    exact le_inf (le_inf hW (hV.trans inf_le_left)) (le_inf hW (hV.trans inf_le_right))

variable [Fintype I] [DecidableEq I]

theorem nativeActualPrincipalSectionLocalization_of_trivializingCover
    (j : Spec A ⟶ X) [IsOpenImmersion j] (T : X.Modules)
    (V : I → X.Opens) (a : I → A) (hV : ∀ i, V i ≤ j.opensRange)
    (preV : ∀ i, j ⁻¹ᵁ (V i) = PrimeSpectrum.basicOpen (a i))
    (cover : j.opensRange ≤ ⨆ i, V i)
    (J : I → Type w) [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    (localFrame : ∀ i, NativeActualChartFreeRetract T (V i) (J i))
    (W : X.Opens) (b : A) (hW : W ≤ j.opensRange)
    (preW : j ⁻¹ᵁ W = PrimeSpectrum.basicOpen b) :
    letI : Module (X.presheaf.obj (op j.opensRange)) (chartSections W T) :=
      nativeActualSectionModule j.opensRange W hW T
    IsLocalizedModule (Submonoid.powers ((nativeActualChartRingIso j).inv b))
      (show chartSections j.opensRange T →ₗ[X.presheaf.obj (op j.opensRange)] chartSections W T from
        nativeActualSectionsRestriction j.opensRange W hW T) := by
  let S := Submonoid.powers ((nativeActualChartRingIso j).inv b)
  apply nativeActualSections_localized_of_finite_cover j.opensRange W hW V hV cover T S
  · intro i
    exact nativeActualPrincipalCut_sections_localizeAtOriginal j T (V i) W (a i) b (hV i) (preV i) preW
      (localFrame i)
  · intro p
    let Q := nativeActualCoverPair V p
    let hQ : Q ≤ j.opensRange := inf_le_left.trans (hV p.1)
    have qRead : j ⁻¹ᵁ Q = PrimeSpectrum.basicOpen (a p.1 * a p.2) := by
      change j ⁻¹ᵁ (V p.1) ⊓ j ⁻¹ᵁ (V p.2) = _
      rw [preV p.1, preV p.2, PrimeSpectrum.basicOpen_mul]
    let P : NativeActualChartFreeRetract T Q (J p.1) := (localFrame p.1).onSubopen inf_le_left
    let Property (Y : X.Opens) :=
      ∀ (hY : Y ≤ Q), NativeActualSectionFaceLocalizesAtOriginal j.opensRange Q Y hQ hY T S
    have onCut : Property (W ⊓ Q) := fun _ =>
      nativeActualPrincipalCut_sections_localizeAtOriginal j T Q W (a p.1 * a p.2) b hQ qRead preW P
    have onPair : Property (nativeActualCoverPair (nativeActualCutCover W V) p) :=
      (nativeActualCutCover_pair_eq_inter W V p).symm ▸ onCut
    exact onPair (nativeActualCutCover_pair_into W V p)

#print axioms nativeActualCutCover_pair_eq_inter
#print axioms nativeActualPrincipalSectionLocalization_of_trivializingCover
end HigherReconstruction.D5ActualAffine
end
