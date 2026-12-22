import HigherReconstruction.IJOrder
import HigherReconstruction.IJResolve

/-!
# One right resolution for the Ext³ source, and the prescribed Matlis pairing on both finite modules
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



namespace Order
open HHBarMap NCCR NCCR.IW HHArityCone
variable (A : Order k R M) [Module.Finite R M] [Module k M] [IsScalarTower k R M]
    [IsAdicComplete (maximalIdeal R) R]

def hull := Matlis.Hull.build A.res

/-- Applicability of IW with the opposite order obtained by transposition.
The seed is the actual residue vector inside Homₖ(R,k). -/
theorem finite_length (iw : Criterion k) : OnLengths R k Γ A.hull.E := by
  obtain ⟨ref,d,θ,_⟩ := A.variance
  letI : Module.IsReflexive R Vᵛ := ref
  exact iw A.S R Vᵛ Γ A.hull.E A.sys A.eqn A.normal A.dim A.res θ d A.bounds A.hull.seed

theorem right_iw (iw : Criterion k) : RightMatlisCY R k Γ A.hull.E :=
  NCCR.IW.matlis A.third (A.finite_length iw)

include A in
theorem right_cy (iw : Criterion k) : RightCY k Γ :=
  NCCR.right_cy R k Γ A.hull.E A.hull.seed A.res (A.right_iw iw)

include A in
omit [Module.Finite R M] [IsAdicComplete (maximalIdeal R) R] in
theorem high : GlobalBound k Γ := NCCR.IW.bound A.third

#print axioms hull
#print axioms finite_length
#print axioms right_iw
#print axioms right_cy
#print axioms high
end Order

end HigherReconstruction.PeifferBar.Adjoined.Modifying

