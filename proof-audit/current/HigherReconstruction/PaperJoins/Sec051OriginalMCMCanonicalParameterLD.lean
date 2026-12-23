import HigherReconstruction.PaperJoins.Sec051OriginalMCMCoefficientEnd
import HigherReconstruction.JXOrder

set_option autoImplicit false
noncomputable section

namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
open FiniteQuotient FiniteQuotient.Standard FiniteQuotient.Recognition
  FiniteQuotient.Recognition.Periodic D5Contact.Formal.Geometry IsLocalRing
open ResidueDual ResidueDual.Series
attribute [local instance] Standard.stable_finite

universe u
variable {S R M : Type u} [CommRing S] [IsLocalRing S] [IsNoetherianRing S] [IsDomain S]
    [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [IsDomain R] [Algebra S R]
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    (K : Type u) [Field K] [Algebra K R] [Module K M] [IsScalarTower K R M]
    [IsAdicComplete (maximalIdeal R) R]
    (h : Hyp S R) (p : Depth.Parameters S 4) (cm : Depth.AtLeast R (R × M) 3)
    (small : DimensionAtMostOne (singularPrimes R))
    (res : Function.Surjective (algebraMap K (R ⧸ maximalIdeal R)))

/-- Supply the actual time in the coefficient chart of the given M.  Neither the
NCCR global-dimension condition nor an Auslander–Reiten comparison is needed. -/
def originalMCMParameterLift51 :
    CechSupport.Lift (AlgEquiv.refl : Stable R M ≃ₐ[K] Stable R M)
      (Standard.source K (originalMCMFreeLocus51 h p cm small) res).chart := by
  let d := Standard.stableDim K (originalMCMFreeLocus51 h p cm small)
  let t := chooseParameter res d
  exact ⟨t.t,t.ht,chosen_X res d⟩

/-- The sole duality input is the named completed local duality comparison for
this actual support and the built hull. It is not a hypothesis about H⁻¹ or CY. -/
def originalMCMCompletedLD51
    (s : (originalMCMParameterLift51 K h p cm small res).Stacks (Matlis.Hull.build res)) :
    CompletedLD.Input (AlgEquiv.refl : Stable R M ≃ₐ[K] Stable R M)
      (Standard.source K (originalMCMFreeLocus51 h p cm small) res).chart
      res (Matlis.Hull.build res) :=
  ((originalMCMParameterLift51 K h p cm small res).applyCitation (Matlis.Hull.build res) s).completed res

#print axioms originalMCMParameterLift51
#print axioms originalMCMCompletedLD51
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
end
