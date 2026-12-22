import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Module

/-! # Invertibility of denominators on the original local End carrier

The action in the conclusion is the scalar action on the R-module of
endomorphisms over the same prime localization, not a field replacement.
-/

namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four

universe u

variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]

theorem originalLocalEndDenominator_isUnit (p : Ideal R) [p.IsPrime] (s : p.primeCompl) :
    IsUnit (algebraMap R (Module.End R
      (Module.End (Localization p.primeCompl) (LocalizedModule p.primeCompl (R × M)))) (s : R)) := by
  let U := Module.End (Localization p.primeCompl) (LocalizedModule p.primeCompl (R × M))
  let f : U →ₗ[R] U := LinearMap.id
  letI : IsLocalizedModule p.primeCompl f :=
    isLocalizedModule_id p.primeCompl U (Localization p.primeCompl)
  exact IsLocalizedModule.map_units f s

#print axioms originalLocalEndDenominator_isUnit

end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four
