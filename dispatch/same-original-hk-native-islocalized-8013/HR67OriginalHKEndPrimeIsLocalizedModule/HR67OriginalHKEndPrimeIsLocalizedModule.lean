import HigherReconstruction.HR67OriginalHKEndPrimeDenominatorUnit
import HigherReconstruction.HR67OriginalHKEndPrimeMapInjective
import HigherReconstruction.HR67OriginalHKEndPrimeClear

/-! # The same original End map localizes its underlying module

All three fields use the prime complement and the same canonical map on
the actual generator from the original geometry. Multiplication after
inverting scalars and all-prime global dimension are separate.
-/

namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Evidence

open D5Contact.Formal.Geometry IsLocalRing ResidueDual.Node.Chart

variable {I k R M : Type} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Fintype I] [IsLocalRing R] [IsDomain R]
  {E : Equation k I R}

theorem actualOriginalEndIsLocalizedModule (X : Evidence E M) (p : Ideal R) [p.IsPrime] :
    IsLocalizedModule p.primeCompl
      (LocalizedModule.map (M := R × M) (N := R × M) p.primeCompl) where
  map_units s := originalLocalEndDenominator_isUnit (M := M) p s
  surj F := by
    obtain ⟨s, a, h, _⟩ := X.actualLocalEndSingleDenominator p F
    refine ⟨(a, s), ?_⟩
    change (s : R) • F = LocalizedModule.map p.primeCompl a
    exact h
  exists_of_eq := by
    intro a b hab
    have eq : a = b :=
      originalLocalEndMap_injective p (X.actualGeneratorPrimeInclusion_injective p) hab
    subst b
    exact ⟨1, rfl⟩

#print axioms actualOriginalEndIsLocalizedModule

end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Evidence
