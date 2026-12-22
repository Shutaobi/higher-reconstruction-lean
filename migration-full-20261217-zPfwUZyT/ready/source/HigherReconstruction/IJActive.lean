import HigherReconstruction.IJOrder

/-!
# The actual singular locus, its equality with the support, and exclusion of A=0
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



open ResidueDual.Series
namespace Order
variable (A : Order k R M) [Module.Finite R M]

def locus : Locus R M where
  singular := singularPrimes R
  dim := A.small
  regular := by
    intro q h out
    have reg : regularSystem q := by
      by_contra bad
      exact out ⟨h,bad⟩
    exact free_generator A.eqn A.sys A.mcm q ((regular_iff_system q).mpr reg)

variable [Module k M] [IsScalarTower k R M]

include A in
theorem support (q : Ideal R) [h : q.IsPrime] :
    supportIdeal R ((C R M).A k) ≤ q ↔ q ∈ A.locus.singular := by
  rw [support_system A.eqn A.sys A.mcm k A.bounds q]
  exact ⟨fun bad => ⟨h,bad⟩,fun ⟨_,bad⟩ => bad⟩

include A in
theorem active : Nontrivial ((C R M).A k) := by
  have le := (A.support (maximalIdeal R)).mpr ⟨inferInstance,A.singular⟩
  refine ⟨0,1,fun e => ?_⟩
  have hm : (1:R) ∈ maximalIdeal R := le (by
    change algebraMap R ((C R M).A k) 1 = 0
    exact (map_one _).trans e.symm)
  exact hm isUnit_one

include A in
theorem nonzero : Nontrivial M := by
  letI := A.active
  rcases subsingleton_or_nontrivial M with h|h
  · have e : (C R M).e = 1 := LinearMap.ext fun _ => Prod.ext rfl (Subsingleton.elim _ _)
    have q := (C R M).q_e k
    rw [e,map_one] at q
    exact (one_ne_zero q).elim
  · exact h

#print axioms locus
#print axioms support
#print axioms active
#print axioms nonzero
end Order

end HigherReconstruction.PeifferBar.Adjoined.Modifying

