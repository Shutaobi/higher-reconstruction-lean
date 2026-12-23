import HigherReconstruction.PaperJoins.Sec051OriginalMCMCoefficientStatement

set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open D5Contact.Formal.Geometry IsLocalRing ResidueDual ResidueDual.Series
open HHBarMap HHBarMap.DGSide PeriodFold PeifferLinear PeifferBridge TwoTerm

universe u
variable {k R Λ : Type u} [Field k] [CommRing R] [Algebra k R] [Ring Λ] [Algebra k Λ]

/-- Fix the identity at the generic word H⁰, before substituting an End
algebra or a concrete matrix factorization. ρ is the original R-action. -/
def literalIdentityCechTarget51 (W : HAdjoin.Data k Λ) [ρ : Algebra R W.words.fragment.H0]
    (P : Pack k W.words.fragment.H0) (t : R) (D : Type u) [Ring D] [Algebra k D] : Type u :=
  OriginalCoefficientAtCech51 (k:=k) (R:=R) (B:=W.words.fragment.H0) (Λ:=Λ) W P
    (AlgEquiv.refl : W.words.fragment.H0 ≃ₐ[k] W.words.fragment.H0) t D

#print axioms literalIdentityCechTarget51
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
end
