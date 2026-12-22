import HigherReconstruction.JHInput
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Algebra.NoZeroSMulDivisors.Basic
import Mathlib.LinearAlgebra.Dual.Defs

/-! # The same original generator injects into each of its prime localizations

The original pushforward supplies reflexivity of R × M. Over the original
domain this gives torsion-freeness, and the actual localization relation
can then cancel its complement-of-prime scalar. No localized End map is
assumed here.
-/

namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four

section PrimeInclusion

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

theorem originalGeneratorPrimeInclusion_injective [NoZeroSMulDivisors R (R × M)]
    (p : Ideal R) [p.IsPrime] :
    Function.Injective (LocalizedModule.mkLinearMap p.primeCompl (R × M)) := by
  intro x y h
  obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_iff_exists p.primeCompl
    (LocalizedModule.mkLinearMap p.primeCompl (R × M))).mp h
  have hs0 : (s : R) ≠ 0 := by
    intro h0
    exact s.property (show (s : R) ∈ p from h0.symm ▸ p.zero_mem)
  exact (smul_right_injective (R × M) hs0)
    (show (s : R) • x = (s : R) • y from hs)

end PrimeInclusion

namespace Evidence

open D5Contact.Formal.Geometry IsLocalRing ResidueDual.Node.Chart

attribute [local instance] Input.ring Input.localRing Input.noetherian Input.domain Input.quotient

variable {I k R M : Type} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Fintype I] [IsLocalRing R] [IsDomain R]
  {E : Equation k I R}

theorem actualGeneratorTorsionFree (X : Evidence E M) : NoZeroSMulDivisors R (R × M) := by
  letI : IsNoetherianRing R := noetherian E
  let T := X.input
  letI : Module.IsReflexive R (R × M) := T.push.reflexive T.sys T.eqn
  infer_instance

theorem actualGeneratorPrimeInclusion_injective (X : Evidence E M) (p : Ideal R) [p.IsPrime] :
    Function.Injective (LocalizedModule.mkLinearMap p.primeCompl (R × M)) := by
  letI := X.actualGeneratorTorsionFree
  exact originalGeneratorPrimeInclusion_injective p

#print axioms originalGeneratorPrimeInclusion_injective
#print axioms actualGeneratorTorsionFree
#print axioms actualGeneratorPrimeInclusion_injective

end Evidence
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four
