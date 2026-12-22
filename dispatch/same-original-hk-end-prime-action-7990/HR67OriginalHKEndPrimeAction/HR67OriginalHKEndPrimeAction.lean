import HigherReconstruction.PeifferStableMap
import Mathlib.RingTheory.Localization.Module

/-! # The original pre-deletion End acts on the actual prime localization

The source is literally the endomorphism ring of the chosen R × M. The
target is the End of that module localized at the specified prime, over
the same scalar localization used in the original support proof. This
does not identify the localization of the End ring or assert finite
global dimension of the localized endomorphism ring.
-/

namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four

open FiniteQuotient

universe u

variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
variable (p : Ideal R) [p.IsPrime]

noncomputable def actualEndPrimeMap :
    Module.End R (R × M) →+*
      Module.End (Localization p.primeCompl) (LocalizedModule p.primeCompl (R × M)) where
  toFun := LocalizedModule.map p.primeCompl
  map_zero' := map_zero (LocalizedModule.map (M := R × M) (N := R × M) p.primeCompl)
  map_one' := LocalizedModule.map_id (M := R × M) p.primeCompl
  map_add' := map_add (LocalizedModule.map (M := R × M) (N := R × M) p.primeCompl)
  map_mul' f g := by
    apply LinearMap.ext
    intro z
    refine LocalizedModule.induction_on ?_ z
    intro x s
    change LocalizedModule.map p.primeCompl (f * g) (LocalizedModule.mk x s) =
      LocalizedModule.map p.primeCompl f
        (LocalizedModule.map p.primeCompl g (LocalizedModule.mk x s))
    calc
      _ = LocalizedModule.mk ((f * g) x) s := LocalizedModule.map_mk p.primeCompl _ _ _
      _ = LocalizedModule.mk (f (g x)) s := rfl
      _ = LocalizedModule.map p.primeCompl f (LocalizedModule.mk (g x) s) :=
        (LocalizedModule.map_mk p.primeCompl f (g x) s).symm
      _ = _ := congrArg (LocalizedModule.map p.primeCompl f)
        (LocalizedModule.map_mk p.primeCompl g x s).symm

theorem actualEndPrimeMap_mk (a : Module.End R (R × M)) (x : R × M)
    (s : p.primeCompl) :
    actualEndPrimeMap p a (LocalizedModule.mk x s) = LocalizedModule.mk (a x) s :=
  LocalizedModule.map_mk p.primeCompl a x s

theorem actualEndPrimeMap_originalFree_mk (x : R × M) (s : p.primeCompl) :
    actualEndPrimeMap p (Standard.C R M).e (LocalizedModule.mk x s) =
      LocalizedModule.mk (x.1, (0 : M)) s :=
  actualEndPrimeMap_mk p (Standard.C R M).e x s

#print axioms actualEndPrimeMap
#print axioms actualEndPrimeMap_mk
#print axioms actualEndPrimeMap_originalFree_mk

end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four
