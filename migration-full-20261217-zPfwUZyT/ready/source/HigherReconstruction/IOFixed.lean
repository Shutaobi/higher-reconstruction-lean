import HigherReconstruction.IOCoefficient
import HigherReconstruction.IKFixed

/-!
# The fixed-φ theorem from stated comparison inputs, for arbitrary choices at both ends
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

namespace Side
variable {A G} (i : A.Side G)
  (s : (balanced ((C R M).data k)).Choice)

variable {U N : Type u} [CommRing U] [Algebra k U] [IsLocalRing U]
  [IsNoetherianRing U] [IsDomain U] [AddCommGroup N] [Module U N]
  [Module.Finite U N] [Module k N] [IsScalarTower k U N]
  [IsAdicComplete (maximalIdeal U) U] {B : Order k U N}
  [Algebra k B.S] [Module B.S N] [IsScalarTower k B.S U]
  [IsScalarTower B.S U N] [IsScalarTower k B.S N] {J : B.Model}
  (j : B.Side J) (t : (balanced ((C U N).data k)).Choice)
  (iw : NCCR.IW.Criterion k) (roots : Block.RootCondition k)
  (cos : letI := A.active; COS.HasEnvelope i.transfer.M i.transfer.m)
  (φ : (C R M).A k ≃ₐ[k] (C U N).A k)

include iw roots cos in
theorem witnessed :
    letI := A.active
    letI := B.active
    fullOver ((C R M).data k) ((C U N).data k) φ ↔
    EqualCyclic ((C R M).data k) ((C U N).data k) φ (Standard.target k A.locus.generator A.res)
      (Standard.target k B.locus.generator B.res)
      ((i.coefficient s).relabel (Standard.actual k))
      ((j.coefficient t).relabel (Standard.actual k)) s t := by
  letI := A.active
  letI := B.active
  exact A.fixed (s:=s) (C₁:=A.geometricChart) (i.coefficient s) i.comparisons iw roots
    B (t:=t) (C₂:=B.geometricChart) (j.coefficient t) j.comparisons cos φ s t

#print axioms witnessed
end Side
end Order

end HigherReconstruction.PeifferBar.Adjoined.Modifying

