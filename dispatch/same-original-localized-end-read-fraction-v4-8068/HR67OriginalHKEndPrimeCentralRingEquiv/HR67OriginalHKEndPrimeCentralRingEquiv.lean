import HigherReconstruction.HR67CentralModuleLocalizationNativeRingEquiv
import HigherReconstruction.HR67OriginalHKEndPrimeAction
import HigherReconstruction.HR67OriginalHKEndPrimeIsLocalizedModule

/-! # The genuine central localization of the original NCCR candidate

The same underlying localization map and its same multiplicative
numerator action are used; the free projector remains the original one.
Nothing here establishes a local global-dimension equality.
-/

namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Evidence

open CentralModuleLocalization D5Contact.Formal.Geometry FiniteQuotient IsLocalRing
  ResidueDual.Node.Chart

variable {I k R M : Type} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Fintype I] [IsLocalRing R] [IsDomain R]
  {E : Equation k I R}

noncomputable def actualOriginalCentralEndRingEquiv (X : Evidence E M) (p : Ideal R) [p.IsPrime] :
    LocalizedModule p.primeCompl (Module.End R (R × M)) ≃+*
      Module.End (Localization p.primeCompl) (LocalizedModule p.primeCompl (R × M)) := by
  let F : Module.End R (R × M) →ₗ[R]
      Module.End (Localization p.primeCompl) (LocalizedModule p.primeCompl (R × M)) :=
    LocalizedModule.map (M := R × M) (N := R × M) p.primeCompl
  let hF : IsLocalizedModule p.primeCompl F := X.actualOriginalEndIsLocalizedModule p
  exact @CentralModuleLocalization.nativeRingEquiv R (Module.End R (R × M))
    (Module.End (Localization p.primeCompl) (LocalizedModule p.primeCompl (R × M)))
    _ _ _ _ _ p.primeCompl F hF
    (fun a b => map_mul (actualEndPrimeMap (M := M) p) a b)

/-- Definitional read into the existing localized-module fraction,
before asking for denominator-one or denominator cancellation. -/
theorem actualOriginalCentralEndRingEquiv_fraction (X : Evidence E M) (p : Ideal R)
    [p.IsPrime] (a : Module.End R (R × M)) (s : p.primeCompl) :
    let F : Module.End R (R × M) →ₗ[R]
        Module.End (Localization p.primeCompl) (LocalizedModule p.primeCompl (R × M)) :=
      LocalizedModule.map (M := R × M) (N := R × M) p.primeCompl
    letI : IsLocalizedModule p.primeCompl F := X.actualOriginalEndIsLocalizedModule p
    X.actualOriginalCentralEndRingEquiv p (LocalizedModule.mk a s) =
      IsLocalizedModule.mk' (S := p.primeCompl) F a s := rfl

theorem actualOriginalCentralEndRingEquiv_mk_one (X : Evidence E M) (p : Ideal R) [p.IsPrime]
    (a : Module.End R (R × M)) :
    X.actualOriginalCentralEndRingEquiv p (LocalizedModule.mk a (1 : p.primeCompl)) =
      actualEndPrimeMap p a := by
  let F : Module.End R (R × M) →ₗ[R]
      Module.End (Localization p.primeCompl) (LocalizedModule p.primeCompl (R × M)) :=
    LocalizedModule.map (M := R × M) (N := R × M) p.primeCompl
  letI : IsLocalizedModule p.primeCompl F := X.actualOriginalEndIsLocalizedModule p
  rw [X.actualOriginalCentralEndRingEquiv_fraction p a (1 : p.primeCompl)]
  change IsLocalizedModule.mk' (S := p.primeCompl) F a (1 : p.primeCompl) = F a
  exact IsLocalizedModule.mk'_one p.primeCompl F a

theorem actualOriginalCentralEndRingEquiv_clear (X : Evidence E M) (p : Ideal R) [p.IsPrime]
    (a : Module.End R (R × M)) (s : p.primeCompl) :
    (s : R) • X.actualOriginalCentralEndRingEquiv p (LocalizedModule.mk a s) =
      actualEndPrimeMap p a := by
  let F : Module.End R (R × M) →ₗ[R]
      Module.End (Localization p.primeCompl) (LocalizedModule p.primeCompl (R × M)) :=
    LocalizedModule.map (M := R × M) (N := R × M) p.primeCompl
  letI : IsLocalizedModule p.primeCompl F := X.actualOriginalEndIsLocalizedModule p
  rw [X.actualOriginalCentralEndRingEquiv_fraction p a s]
  change (s : R) • IsLocalizedModule.mk' (S := p.primeCompl) F a s = F a
  exact IsLocalizedModule.mk'_cancel' F a s

theorem actualOriginalCentralEndRingEquiv_free_mk (X : Evidence E M) (p : Ideal R) [p.IsPrime]
    (x : R × M) (s : p.primeCompl) :
    X.actualOriginalCentralEndRingEquiv p
      (LocalizedModule.mk (Standard.C R M).e (1 : p.primeCompl)) (LocalizedModule.mk x s) =
      LocalizedModule.mk (x.1, (0 : M)) s := by
  calc
    _ = actualEndPrimeMap p (Standard.C R M).e (LocalizedModule.mk x s) :=
      LinearMap.congr_fun (X.actualOriginalCentralEndRingEquiv_mk_one p (Standard.C R M).e) _
    _ = _ := actualEndPrimeMap_originalFree_mk p x s

#print axioms actualOriginalCentralEndRingEquiv
#print axioms actualOriginalCentralEndRingEquiv_fraction
#print axioms actualOriginalCentralEndRingEquiv_mk_one
#print axioms actualOriginalCentralEndRingEquiv_clear
#print axioms actualOriginalCentralEndRingEquiv_free_mk

end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Evidence
