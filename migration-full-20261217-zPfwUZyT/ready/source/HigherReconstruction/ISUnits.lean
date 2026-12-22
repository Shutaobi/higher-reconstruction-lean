import HigherReconstruction.ISCenter
import Mathlib.Algebra.Group.Units.Equiv

/-!
# The ambiguity group expressed with the literal finite-length quotient, not its chosen model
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



open ResidueDual ResidueDual.Series
attribute [local instance] Series.isLocal Series.isNoetherian Standard.stable_finite Clean.base

theorem unique_pull {X Y : Type u} (e : X ≃ Y) {p : Y → Prop} (h : ∃! y, p y) :
    ∃! x, p (e x) := by
  obtain ⟨y,v,u⟩ := h
  exact ⟨e.symm y,(congrArg p (e.apply_symm_apply y)).mpr v,
    fun x w => e.injective ((u (e x) w).trans (e.apply_symm_apply y).symm)⟩

namespace Generator
variable (D : Generator k R M) [Module.Finite R M] [Module k M] [IsScalarTower k R M]
  [IsAdicComplete (maximalIdeal R) R]

def centerUnits : (Subring.center (Clean R ((C R M).A k)))ˣ ≃* (Subring.center D.target.R)ˣ :=
  Units.mapEquiv (Subring.centerCongr (Standard.derivedSide k D.locus.generator D.res).toRingEquiv).toMulEquiv

theorem centerUnits_value (u : (Subring.center (Clean R ((C R M).A k)))ˣ) :
    (D.centerUnits u).val.val = Standard.derivedSide k D.locus.generator D.res u.val.val := rfl

theorem normalized (p q : Represents ((C R M).data k) D.target) :
    ∃! u : (Subring.center (Clean R ((C R M).A k)))ˣ,
      ∀ x, q.e x = (D.centerUnits u).val • p.e x :=
  unique_pull D.centerUnits.toEquiv (p.unit q)

#print axioms unique_pull
#print axioms centerUnits
#print axioms centerUnits_value
#print axioms normalized
end Generator

end HigherReconstruction.PeifferBar.Adjoined.Modifying

