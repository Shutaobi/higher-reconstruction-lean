import HigherReconstruction.IWFree
import HigherReconstruction.ITOrbit
import HigherReconstruction.ISUnits

/-!
# The intrinsic cyclic test for ordinary modifying generators; no degree-zero compatibility required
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

def selected (c : D.Inputs) : Represents ((C R M).data k) D.target :=
  Classical.choice (D.without_mark c)

def invariant (c : D.Inputs) := (D.selected c).line

theorem agree (c : D.Inputs) (p : Represents ((C R M).data k) D.target) :
    D.invariant c = p.line := (D.selected c).independent p

theorem geom_odd_free (c : D.Inputs) :
    Nonempty (Represents ((C R M).data k) D.target) ∧
    Nonempty (bimoduleEnd D.target.chart.actions ≃ₐ[k] Subalgebra.center k (Clean R ((C R M).A k))) ∧
    (∀ p q : Represents ((C R M).data k) D.target,
      ∃! u : (Subring.center (Clean R ((C R M).A k)))ˣ, ∀ x, q.e x = (D.centerUnits u).val • p.e x) :=
  ⟨D.without_mark c, ⟨D.actualEnd⟩, D.normalized⟩

theorem empty (h : Subsingleton M) : D.invariant (D.automatic h) = {0} := by
  letI := (Standard.zero_iff k D.noFree).mpr h
  exact (D.selected (D.automatic h)).vanishes

variable {U N : Type u} [CommRing U] [Algebra k U] [IsLocalRing U]
  [IsNoetherianRing U] [IsDomain U] [AddCommGroup N] [Module U N]
  [Module.Finite U N] [Module k N] [IsScalarTower k U N]
  [IsAdicComplete (maximalIdeal U) U] (E : Generator k U N)
  [Algebra k E.S] [Module E.S N] [IsScalarTower k E.S U]
  [IsScalarTower E.S U N] [IsScalarTower k E.S N]
  (c : D.Inputs) (d : E.Inputs)
  (φ : (C R M).A k ≃ₐ[k] (C U N).A k)

theorem first :
    windowOver ((C R M).data k) ((C U N).data k) φ ↔
      (D.target.chart.intrinsic E.target.chart φ).change.transportEquiv '' D.invariant c =
        E.invariant d :=
  (D.selected c).first (E.selected d) φ

#print axioms selected
#print axioms invariant
#print axioms agree
#print axioms geom_odd_free
#print axioms empty
#print axioms first
end Generator

end HigherReconstruction.PeifferBar.Adjoined.Modifying

