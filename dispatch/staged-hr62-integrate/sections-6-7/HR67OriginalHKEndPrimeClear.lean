import HigherReconstruction.HR67OriginalHKEndGeneratorPrimeInclusion
import HigherReconstruction.PeifferClear
import Mathlib.RingTheory.Localization.Module

/-! # One denominator for an endomorphism of the actual localized generator

The lift clears one element of the same prime complement on all inputs.
The remainder of the localized End universal property is separate.
-/

namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four

open FiniteQuotient

section PrimeClear

universe u

variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
  [Module.Finite R (R × M)]

theorem originalLocalEndSingleDenominator (p : Ideal R) [p.IsPrime]
    (inj : Function.Injective (LocalizedModule.mkLinearMap p.primeCompl (R × M)))
    (F : Module.End (Localization p.primeCompl) (LocalizedModule p.primeCompl (R × M))) :
    ∃ (s : p.primeCompl) (a : Module.End R (R × M)),
      (s : R) • F = LocalizedModule.map p.primeCompl a ∧
      ∀ (x : R × M) (t : p.primeCompl),
        (s : R) • F (LocalizedModule.mk x t) = LocalizedModule.mk (a x) t := by
  let J := LocalizedModule.mkLinearMap p.primeCompl (R × M)
  let v := (F.restrictScalars R).comp J
  obtain ⟨s, a, h⟩ := FiniteQuotient.clear p.primeCompl v J inj
  have hfull : (s : R) • F = LocalizedModule.map p.primeCompl a := by
    apply LinearMap.restrictScalars_injective R
    apply IsLocalizedModule.linearMap_ext p.primeCompl J J
    apply LinearMap.ext
    intro x
    change (s : R) • F (J x) = LocalizedModule.map p.primeCompl a (J x)
    calc
      _ = J (a x) := (h x).symm
      _ = _ := (LocalizedModule.map_mk p.primeCompl a x (1 : p.primeCompl)).symm
  refine ⟨s, a, hfull, fun x t => ?_⟩
  calc
    _ = LocalizedModule.map p.primeCompl a (LocalizedModule.mk x t) :=
      LinearMap.congr_fun hfull _
    _ = _ := LocalizedModule.map_mk p.primeCompl a x t

end PrimeClear

namespace Evidence

open D5Contact.Formal.Geometry IsLocalRing ResidueDual.Node.Chart

variable {I k R M : Type} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Fintype I] [IsLocalRing R] [IsDomain R]
  {E : Equation k I R}

theorem actualLocalEndSingleDenominator (X : Evidence E M) (p : Ideal R) [p.IsPrime]
    (F : Module.End (Localization p.primeCompl) (LocalizedModule p.primeCompl (R × M))) :
    ∃ (s : p.primeCompl) (a : Module.End R (R × M)),
      (s : R) • F = LocalizedModule.map p.primeCompl a ∧
      ∀ (x : R × M) (t : p.primeCompl),
        (s : R) • F (LocalizedModule.mk x t) = LocalizedModule.mk (a x) t := by
  letI : IsNoetherianRing R := noetherian E
  letI : Module.Finite R M := X.input.finite
  letI : Module.Finite R (R × M) := Fibre.McKay.finite_pair
  exact originalLocalEndSingleDenominator p (X.actualGeneratorPrimeInclusion_injective p) F

#print axioms originalLocalEndSingleDenominator
#print axioms actualLocalEndSingleDenominator

end Evidence
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four
