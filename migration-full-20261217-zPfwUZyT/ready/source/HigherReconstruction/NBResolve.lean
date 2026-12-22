import HigherReconstruction.NBProjective

/-!
# Restrict the actual NCCR resolution by e, then localize
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open IsLocalRing ResidueDual.Series Standard
open scoped Classical
universe u

variable {T G : Type u} [CommRing T] [AddCommGroup G] [Module T G]
  (S : Submonoid T) [Module.Free (Localization S) (LocalizedModule S G)] (C : Corner T G)

theorem localized_finite (X : Type u) [AddCommGroup X] [Module T X] [Module.Finite T X] :
    Module.Finite (Localization S) (LocalizedModule S X) :=
  finite_localized S (Localization S) (LocalizedModule.mkLinearMap S X)

attribute [local instance] localized_finite

variable [IsNoetherianRing T]

theorem resolve {X : Type u} [AddCommGroup X] [Module T X]
    [Module (Module.End T G)ᵐᵒᵖ X] [IsScalarTower T (Module.End T G)ᵐᵒᵖ X]
    [Module.Finite T X] {n : ℕ} (r : Resolution T (Module.End T G)ᵐᵒᵖ X n) :
    ∀ (N : Type u) [AddCommGroup N] [Module (Localization S) N] [Module.Finite (Localization S) N],
      (LocalizedModule S (C.cutE X) ≃ₗ[Localization S] N) →
      Resolution (Localization S) (Localization S) N n := by
  induction r with
  | base X =>
    intro N _ _ _ e
    letI := localized_projective S C X
    letI := Module.Projective.of_equiv e
    exact .base _
  | @step X P K _ _ _ _ _   _ _ _ _ _ _   _ _ _ _ _   i p inj onto exactness _ rest ih =>
    intro N _ _ _ e
    letI := localized_projective S C P
    let I := LocalizedModule.map S (C.cutMap i)
    let B := LocalizedModule.map S (C.cutMap p)
    have hi : Function.Injective I := LocalizedModule.map_injective _ _ (C.cut_inj inj)
    have hb : Function.Surjective B := LocalizedModule.map_surjective _ _ (C.cut_onto onto)
    apply Resolution.step I (e.toLinearMap.comp B) hi (e.surjective.comp hb) _ (ih _ (LinearEquiv.refl _ _))
    intro y
    have ez : e (B y) = 0 ↔ B y = 0 := (map_eq_zero_iff e e.injective)
    exact ez.trans (exact_at S _ _ (C.cut_exact exactness) y)

attribute [local instance] Corner.homRight Corner.homTower
variable [Module.Finite T G]

include C in
theorem every_module (gd : ThreeBound T (Module.End T G)ᵐᵒᵖ)
    (N : Type u) [AddCommGroup N] [Module T N] [Module.Finite T N] :
    ∃ n ≤ 3, Resolution (Localization S) (Localization S) (LocalizedModule S N) n := by
  obtain ⟨n,hn,r⟩ := gd (G →ₗ[T] N)
  let e := IsLocalizedModule.mapEquiv S (LocalizedModule.mkLinearMap S _)
    (LocalizedModule.mkLinearMap S _) (Localization S) (C.evalHom N)
  exact ⟨n,hn,resolve S C r _ e⟩

#print axioms resolve
#print axioms every_module
end HigherReconstruction.FiniteQuotient.Recognition
