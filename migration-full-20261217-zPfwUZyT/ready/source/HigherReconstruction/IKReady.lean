import HigherReconstruction.IKCompare

/-!
# Apply the three-dimensional calculation without changing the transferred model or the coefficient chart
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


open HHArityCone Rebase HHBarMap HHBarMap.DGSide PeifferLinear PeifferBridge TwoTerm ResidueDual Series
attribute [local instance] Series.isLocal Series.isNoetherian Corner.finite
namespace Order
variable (A : Order k R M) [Module.Finite R M] [Module k M] [IsScalarTower k R M]
  [IsAdicComplete (maximalIdeal R) R]
  {s : (balanced ((C R M).data k)).Choice}
  {C₁ : ResidueDual.Chart k (Standard.source k A.locus.generator A.res).R}
  (p : ResidueDual.Chart.Duality (Standard.source k A.locus.generator A.res).chart
    C₁ (pull (actual k) (Kernel.actions s)))
  (a : A.ComparisonsAt) (iw : NCCR.IW.Criterion k) (roots : Block.RootCondition k)
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 65000

def stage :
    letI := A.active
    ThreeData (presentation ((C R M).data k)) := by
  letI := A.active
  exact Adjoined.three ((C R M).data k) R (p.relabel (actual k)) (A.inputs iw a) roots A.res

theorem same_model :
    letI := A.active
    (A.stage p a iw roots).M = a.transfer.M := rfl

#print axioms stage
#print axioms same_model
end Order

end HigherReconstruction.PeifferBar.Adjoined.Modifying

