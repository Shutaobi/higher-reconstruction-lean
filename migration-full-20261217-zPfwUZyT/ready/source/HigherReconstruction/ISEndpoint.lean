import HigherReconstruction.ISBooth
import HigherReconstruction.ISCenter
import HigherReconstruction.IQZero

/-!
# Proposition geom:odd for every modifying generator, including M=0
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


open ResidueDual ResidueDual.Series Fibre Fibre.Frame Odd
attribute [local instance] Series.isLocal Series.isNoetherian Standard.stable_finite

namespace Generator
variable (D : Generator k R M) [Module.Finite R M] [Module k M] [IsScalarTower k R M]
  [IsAdicComplete (maximalIdeal R) R]
  [Algebra k D.S] [Module D.S M] [IsScalarTower k D.S R]
  [IsScalarTower D.S R M] [IsScalarTower k D.S M]

local notation "φ₀" => (AlgEquiv.refl : Stable R M ≃ₐ[k] Stable R M)
local notation "Q₀" => D.pack.chart
set_option maxRecDepth 14000
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 160000

open HHBarMap HHBarMap.DGSide PeriodFold MF PeifferLinear PeifferBridge TwoTerm
attribute [local instance] Period.totalRing Period.totalAlg Period.totalModule
  Period.foldRing Period.foldAlg Period.foldModule

attribute [local instance] Clean.base

/-- No comparisons are required for a zero module. Otherwise all
citations are on the actual frame of the given module. -/
def Sources : Prop := ∀ h : Nontrivial M, Nonempty (D.Citations (D.slice h))

theorem odd (c : D.Sources) : Nonempty (Represents ((C R M).data k) D.target) := by
  rcases subsingleton_or_nontrivial M with z | h
  · exact (zero_module D.noFree D.target z).2.2.2.1
  · obtain ⟨a⟩ := c h
    exact ⟨a.represents h⟩

theorem geom_odd (c : D.Sources) :
    Nonempty (Represents ((C R M).data k) D.target) ∧
    Nonempty (bimoduleEnd D.target.chart.actions ≃ₐ[k]
      Subalgebra.center k (Clean R ((C R M).A k))) ∧
    (∀ p q : Represents ((C R M).data k) D.target,
      ∃! u : (Subring.center D.target.R)ˣ, ∀ x,
        q.e x = (u : Subring.center D.target.R) • p.e x) :=
  ⟨D.odd c,⟨D.actualEnd⟩,fun p q => p.unit q⟩

#print axioms Sources
#print axioms odd
#print axioms geom_odd
end Generator

end HigherReconstruction.PeifferBar.Adjoined.Modifying

