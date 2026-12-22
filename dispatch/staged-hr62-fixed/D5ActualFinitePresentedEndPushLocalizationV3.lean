import D5ActualFinitePresentedEndLocalization
import HigherReconstruction.GGStalk

/-! Compare the manuscript's literal localized push map with the
endomorphism action on a genuine localized section module. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer
universe u
variable {R A M N E : Type u} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [Module A N] [IsScalarTower R A N] [AddCommGroup E] [Module R E]
  (S : Submonoid R) [IsLocalization S A]
  (r : M →ₗ[R] N) [IsLocalizedModule S r]

theorem actualEndLocalization_commutes_with_push_action
    (u : E →ₗ[R] Module.End R M) (v : E →ₗ[R] Module.End A N)
    (hv : ∀ (e : E) (x : M), v e (r x) = r (u e x)) :
    (IsLocalizedModule.mapExtendScalars S r r A).comp u = v := by
  apply LinearMap.ext
  intro e
  apply LinearMap.restrictScalars_injective R
  apply IsLocalizedModule.linearMap_ext S r r
  apply LinearMap.ext
  intro x
  exact (actualFinitePresentedModuleEndLocalization_reads (A := A) S r (u e) x).trans (hv e x).symm

theorem actualFinitePresentedEndPush_localized_bijective
    [Module.FinitePresentation R M]
    (u : E →ₗ[R] Module.End R M) (v : E →ₗ[R] Module.End A N)
    [IsLocalizedModule S v]
    (hv : ∀ (e : E) (x : M), v e (r x) = r (u e x)) :
    Function.Bijective (Zariski.localized (X := E) (Y := Module.End R M) S u) := by
  let lE : E →ₗ[R] LocalizedModule S E := LocalizedModule.mkLinearMap S E
  let lH : Module.End R M →ₗ[R] LocalizedModule S (Module.End R M) := LocalizedModule.mkLinearMap S (Module.End R M)
  let lN : Module.End R M →ₗ[R] Module.End A N := IsLocalizedModule.mapExtendScalars S r r A
  letI : IsLocalizedModule S lN := actualFinitePresentedModuleEndLocalization (A := A) S r
  let eE := IsLocalizedModule.linearEquiv S lE v
  let eH := IsLocalizedModule.linearEquiv S lH lN
  have reads := actualEndLocalization_commutes_with_push_action S r u v hv
  have comm : eH.toLinearMap.comp (Zariski.localized (X := E) (Y := Module.End R M) S u) = eE.toLinearMap := by
    apply IsLocalizedModule.linearMap_ext S lE lN
    apply LinearMap.ext
    intro x
    change eH (Zariski.localized (X := E) (Y := Module.End R M) S u (lE x)) = eE (lE x)
    calc
      _ = eH (lH (u x)) := congrArg eH (Zariski.on_point (X := E) (Y := Module.End R M) S u x)
      _ = lN (u x) := IsLocalizedModule.linearEquiv_apply S lH lN (u x)
      _ = v x := LinearMap.congr_fun reads x
      _ = eE (lE x) := (IsLocalizedModule.linearEquiv_apply S lE v x).symm
  have atElement (x : LocalizedModule S E) :
      eH (Zariski.localized (X := E) (Y := Module.End R M) S u x) = eE x := LinearMap.congr_fun comm x
  constructor
  · intro x y h
    apply eE.injective
    exact (atElement x).symm.trans ((congrArg eH h).trans (atElement y))
  · intro y
    obtain ⟨x, hx⟩ := eE.surjective (eH y)
    exact ⟨x, eH.injective ((atElement x).trans hx)⟩

theorem actualFiniteEndPush_localized_bijective_of_noetherian
    [IsNoetherianRing R] [Module.Finite R M]
    (u : E →ₗ[R] Module.End R M) (v : E →ₗ[R] Module.End A N)
    [IsLocalizedModule S v]
    (hv : ∀ (e : E) (x : M), v e (r x) = r (u e x)) :
    Function.Bijective (Zariski.localized (X := E) (Y := Module.End R M) S u) := by
  letI : Module.FinitePresentation R M := Module.finitePresentation_of_finite R M
  exact actualFinitePresentedEndPush_localized_bijective S r u v hv

#print axioms actualEndLocalization_commutes_with_push_action
#print axioms actualFinitePresentedEndPush_localized_bijective
#print axioms actualFiniteEndPush_localized_bijective_of_noetherian
end HigherReconstruction.D5ActualAffine
end
