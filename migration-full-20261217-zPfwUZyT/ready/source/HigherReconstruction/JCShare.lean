import HigherReconstruction.JCRaw
import HigherReconstruction.IJOrder

/-!
# The ordinary stable-algebra mark detects the isolated branch independently of dg comparisons
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic
open D5Contact.Formal.Geometry IsLocalRing
set_option maxRecDepth 6200
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 65000
variable {k R M : Type} [Field k] [CommRing R] [Algebra k R]
  [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
  [AddCommGroup M] [Module R M]
local notation "Γ" => Module.End R (R × M)
local notation "V" => R × M
local notation "Vᵛ" => Module.Dual R (R × M)

open PCDual PCDual.Joint PCDual.Ordinary PCDual.Handoff PCDual.GZ.Jacobi
open Moser.AffineZariski
open Moser.InverseLimit (AffineNullstellensatz)


namespace OneCurve
variable [Module.Finite R M] [Module k M] [IsScalarTower k R M]
  {U N : Type} [CommRing U] [Algebra k U] [IsLocalRing U]
  [IsNoetherianRing U] [IsDomain U] [AddCommGroup N] [Module U N]
  [Module.Finite U N] [Module k N] [IsScalarTower k U N]

theorem shared (A : Order k R M) (B : Order k U N) (φ : Stable R M ≃ₐ[k] Stable U N) :
    Isolated R ↔ Isolated U :=
  common_locus (stated φ) A.bounds B.bounds
    (free_generator A.eqn A.sys A.mcm) (free_generator B.eqn B.sys B.mcm) A.res B.res

/-- In the isolated case the lift uses precisely the given stable isomorphism.
In the other case we exhibit its possibly different inducing zigzag. -/
def Origin (φ : Stable R M ≃ₐ[k] Stable U N) (ψ : (C R M).A k ≃ₐ[k] (C U N).A k) : Prop :=
  (Isolated R → ψ = stated φ) ∧
  (¬ Isolated R → ∃ z : PCDual.Ordinary.DG.Zigzag
    (Source.dg ((C R M).data k)) (Source.dg ((C U N).data k)),
    induced ((C R M).data k) ((C U N).data k) z = ψ)

#print axioms shared
#print axioms Origin
end OneCurve
end HigherReconstruction.PeifferBar.Adjoined.Modifying

