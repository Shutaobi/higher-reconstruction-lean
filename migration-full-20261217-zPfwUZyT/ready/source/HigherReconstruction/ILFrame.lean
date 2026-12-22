import HigherReconstruction.ILCommon

/-!
# Construct the matrix factorization and identify its actual cokernel with M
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
variable (A : Order k R M) [Module.Finite R M] [Module k M] [IsScalarTower k R M]
  [Module A.S M] [IsScalarTower A.S R M]

/-- Presentation of the prescribed module, not of its stable class. -/
structure Model (A : Order k R M) [Module A.S M] where
  m : ℕ
  n : ℕ
  F : Fibre.MF A.S A.eqn.w m n
  U : Fibre.Frame (h:=A.eqn) F M

theorem exists_model : Nonempty A.Model := by
  obtain ⟨m,n,⟨e⟩⟩ := mcm_presentation A.eqn A.sys A.columns.1
  obtain ⟨d,first⟩ := A.eqn.pair e
  exact ⟨⟨m,n,⟨d.B,d.A,d.BA,d.AB⟩,⟨e,first⟩⟩⟩

def model : A.Model := Classical.choice A.exists_model

theorem no_layer : A.model.U.FourThree := A.four_three A.model.U

#print axioms exists_model
#print axioms model
#print axioms no_layer
end Order

end HigherReconstruction.PeifferBar.Adjoined.Modifying

