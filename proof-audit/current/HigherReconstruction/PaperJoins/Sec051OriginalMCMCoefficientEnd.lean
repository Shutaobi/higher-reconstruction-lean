import HigherReconstruction.IJOrder
import HigherReconstruction.PeifferGenerator
import HigherReconstruction.PeifferStableIW
import HigherReconstruction.PeifferOmegaEnd
import HigherReconstruction.PeifferFiniteOmega

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
open FiniteQuotient FiniteQuotient.Standard FiniteQuotient.Recognition
  FiniteQuotient.Recognition.Periodic D5Contact.Formal.Geometry IsLocalRing ResidueDual

universe u
variable {S R M : Type u} [CommRing S] [IsLocalRing S] [IsNoetherianRing S] [IsDomain S]
  [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [IsDomain R] [Algebra S R]
  [AddCommGroup M] [Module R M] [Module.Finite R M]

def originalMCMFreeLocus51 (h : Hyp S R) (p : Depth.Parameters S 4)
    (cm : Depth.AtLeast R (R × M) 3)
    (small : DimensionAtMostOne (singularPrimes R)) : Locus R (R × M) := by
  let L : Locus R M := {
    singular := singularPrimes R
    dim := small
    regular := by
      intro P hp out
      have good : regularSystem P := by
        by_contra bad
        exact out ⟨hp, bad⟩
      exact free_generator h p cm P ((regular_iff_system P).mpr good) }
  exact L.generator

variable (K : Type u) [Field K] [Algebra K R] [Module K M] [IsScalarTower K R M]
  [IsAdicComplete (maximalIdeal R) R]
  (h : Hyp S R) (p : Depth.Parameters S 4) (cm : Depth.AtLeast R (R × M) 3)
  (small : DimensionAtMostOne (singularPrimes R))
  (res : Function.Surjective (algebraMap K (R ⧸ maximalIdeal R)))

def originalMCMCoefficientEnd51 :
    bimoduleEnd (_root_.HigherReconstruction.FiniteQuotient.Standard.target K (originalMCMFreeLocus51 h p cm small) res).chart.actions ≃ₐ[K]
      Subalgebra.center K (Clean R ((C R M).A K)) := by
  let L := originalMCMFreeLocus51 h p cm small
  let e := (_root_.HigherReconstruction.FiniteQuotient.Standard.derivedSide K L res).symm
  let z : Subalgebra.center K (_root_.HigherReconstruction.FiniteQuotient.Standard.target K L res).R ≃ₐ[K]
      Subalgebra.center K (Clean R ((C R M).A K)) :=
    { (Subring.centerCongr e.toRingEquiv) with
      commutes' := fun c => Subtype.ext (e.commutes c) }
  exact (_root_.HigherReconstruction.FiniteQuotient.Standard.target K L res).chart.endIso.trans z

theorem originalFiniteCoefficient51 [Module.Finite K ((C R M).A K)] :
    Subsingleton (Clean R ((C R M).A K)) ∧
      Subsingleton (Omega K (_root_.HigherReconstruction.FiniteQuotient.Standard.target K (originalMCMFreeLocus51 h p cm small) res).R) := by
  let L := originalMCMFreeLocus51 h p cm small
  have s : Subsingleton (_root_.HigherReconstruction.FiniteQuotient.Standard.target K L res).R := (_root_.HigherReconstruction.FiniteQuotient.Standard.target K L res).chart.reduced_zero
  exact ⟨⟨fun x y => (_root_.HigherReconstruction.FiniteQuotient.Standard.derivedSide K L res).injective (@Subsingleton.elim _ s _ _)⟩,
    (_root_.HigherReconstruction.FiniteQuotient.Standard.target K L res).chart.omega_zero⟩

#print axioms originalMCMFreeLocus51
#print axioms originalMCMCoefficientEnd51
#print axioms originalFiniteCoefficient51

end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
