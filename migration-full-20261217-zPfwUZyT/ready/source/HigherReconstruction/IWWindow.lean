import HigherReconstruction.IWOrder
import HigherReconstruction.ITOrbit

/-!
# Specified φ survives the two independent temporary chart changes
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

namespace Order
variable (A : Order k R M) [Module.Finite R M] [Module k M] [IsScalarTower k R M]
  [IsAdicComplete (maximalIdeal R) R]
  [Algebra k A.S] [Module A.S M] [IsScalarTower k A.S R]
  [IsScalarTower A.S R M] [IsScalarTower k A.S M]
  (G : A.Model)

local notation "φ₀" => (AlgEquiv.refl : Stable R M ≃ₐ[k] Stable R M)
local notation "Q₀" => A.pack.chart
set_option maxRecDepth 14000
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 160000

open HHBarMap HHBarMap.DGSide PeriodFold MF PeifferLinear PeifferBridge TwoTerm
attribute [local instance] Period.totalRing Period.totalAlg Period.totalModule
  Period.foldRing Period.foldAlg Period.foldModule

namespace Unmarked
variable {A G} (i : A.Unmarked G)

def read : Represents ((C R M).data k) (Standard.target k A.locus.generator A.res) := by
  letI := A.active
  exact i.normal (Classical.choice (balanced ((C R M).data k)).choices_exist)

def postnikov : Set (Standard.target k A.locus.generator A.res).chart.actions.HH3 :=
  i.read.line

theorem identity_return (s : (balanced ((C R M).data k)).Choice) :
    letI := A.active
    (i.temporary.chart.intrinsic (Standard.target k A.locus.generator A.res).chart AlgEquiv.refl).change.transportEquiv ''
      (Represents.fromBalanced ((C R M).data k) i.temporary (i.coefficient s)).line = i.postnikov := by
  letI := A.active
  exact ((Represents.fromBalanced ((C R M).data k) i.temporary (i.coefficient s)).first i.read AlgEquiv.refl).mp
    (Represents.refl _)

variable {U N : Type u} [CommRing U] [Algebra k U] [IsLocalRing U]
  [IsNoetherianRing U] [IsDomain U] [AddCommGroup N] [Module U N]
  [Module.Finite U N] [Module k N] [IsScalarTower k U N]
  [IsAdicComplete (maximalIdeal U) U] {B : Order k U N}
  [Algebra k B.S] [Module B.S N] [IsScalarTower k B.S U]
  [IsScalarTower B.S U N] [IsScalarTower k B.S N] {J : B.Model}
  (j : B.Unmarked J)
  (iw : NCCR.IW.Criterion k) (roots : Block.RootCondition k)
  (cos : letI := A.active; COS.HasEnvelope i.transfer.M i.transfer.m)
  (φ : (C R M).A k ≃ₐ[k] (C U N).A k)


include j iw roots cos in
theorem window :
    fullOver ((C R M).data k) ((C U N).data k) φ ↔
      windowOver ((C R M).data k) ((C U N).data k) φ := by
  letI := A.active
  letI := B.active
  exact full_iff_window ((C R M).data k) ((C U N).data k) φ (i.stage iw roots) (j.stage iw roots) roots R A.res cos

include iw roots cos in
theorem higher :
    fullOver ((C R M).data k) ((C U N).data k) φ ↔
      ((Standard.target k A.locus.generator A.res).chart.intrinsic
        (Standard.target k B.locus.generator B.res).chart φ).change.transportEquiv '' i.postnikov =
        j.postnikov :=
  (i.window j iw roots cos φ).trans (i.read.first j.read φ)

#print axioms read
#print axioms postnikov
#print axioms identity_return
#print axioms window
#print axioms higher
end Unmarked
end Order

end HigherReconstruction.PeifferBar.Adjoined.Modifying

