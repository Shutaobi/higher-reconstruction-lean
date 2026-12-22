import HigherReconstruction.IJActive
import HigherReconstruction.IJIW
import HigherReconstruction.PeifferKoszulStage

/-!
# Keep transfer, BCL restriction and Booth's marked period on the same h-adjoined side
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic
open D5Contact.Formal.Geometry IsLocalRing
universe u
set_option maxRecDepth 6200
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 65000
variable {k R M : Type u} [Field k] [CommRing R] [Algebra k R]
  [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
  [AddCommGroup M] [Module R M]
local notation "Γ" => Module.End R (R × M)
local notation "V" => R × M
local notation "Vᵛ" => Module.Dual R (R × M)



open HHBarMap HHBarMap.DGSide
namespace Order
variable (A : Order k R M) [Module.Finite R M] [Module k M] [IsScalarTower k R M]

/-- Separate comparison inputs from the previously defined Comparisons:
strictly unital transfer, BCL restriction, a dg algebra L with the given
Booth comparison, and a period of degree −2 on this same L. -/
abbrev ComparisonsAt :=
  letI := A.active
  Comparisons ((C R M).data k)

variable [IsAdicComplete (maximalIdeal R) R] (iw : NCCR.IW.Criterion k)
    (a : A.ComparisonsAt)

def ordinary :
    letI := A.active
    OrdinaryNCCR ((C R M).data k) R := by
  letI := A.active
  exact
    { transfer := a.transfer
      bcl := a.bcl
      third := A.third
      E := A.hull.E
      hull := A.hull.seed
      iw := A.right_iw iw
      L := a.L
      booth := a.booth
      period := a.period }

/-- This form uses exactly one bounded ordinary resolution of the source
in every degree for each pair of right modules. -/
def inputs :
    letI := A.active
    Inputs ((C R M).data k) R := by
  letI := A.active
  exact
    { transfer := a.transfer
      bcl := a.bcl
      dimension := A.high
      E := A.hull.E
      hull := A.hull.seed
      iw := A.right_iw iw
      L := a.L
      booth := a.booth
      period := a.period }

theorem same_inputs : letI := A.active; (A.ordinary iw a).inputs = A.inputs iw a := rfl
theorem same_period : letI := A.active; (A.inputs iw a).period = a.period := rfl
theorem same_booth : letI := A.active; (A.inputs iw a).booth = a.booth := rfl
theorem same_transfer : letI := A.active; (A.inputs iw a).transfer = a.transfer := rfl

#print axioms ComparisonsAt
#print axioms ordinary
#print axioms inputs
#print axioms same_inputs
#print axioms same_period
#print axioms same_booth
#print axioms same_transfer
end Order

end HigherReconstruction.PeifferBar.Adjoined.Modifying

