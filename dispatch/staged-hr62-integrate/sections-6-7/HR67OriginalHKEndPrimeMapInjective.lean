import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Module

/-! # Numerator endomorphisms are detected on the original generator

Injectivity of the genuine module localization map is the only input:
the localized End map is the canonical Mathlib map on this very module.
-/

namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four

universe u

variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]

theorem originalLocalEndMap_injective (p : Ideal R) [p.IsPrime]
    (inj : Function.Injective (LocalizedModule.mkLinearMap p.primeCompl (R × M))) :
    Function.Injective (LocalizedModule.map
      (M := R × M) (N := R × M) p.primeCompl) := by
  intro a b h
  apply LinearMap.ext
  intro x
  apply inj
  have e := LinearMap.congr_fun h (LocalizedModule.mk x (1 : p.primeCompl))
  simpa only [LocalizedModule.mkLinearMap_apply, LocalizedModule.map_mk] using e

#print axioms originalLocalEndMap_injective

end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four
