import HigherReconstruction.JCFinite
import HigherReconstruction.IXGenerated

/-!
# Support and isolated lifting with no arbitrary choice of duality or section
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

include A in
omit [IsAdicComplete (maximalIdeal R) R] [Algebra k A.S] [Module A.S M]
    [IsScalarTower k A.S R] [IsScalarTower A.S R M] [IsScalarTower k A.S M] in
theorem isolated_iff : Isolated R ↔ Module.Finite k ((C R M).A k) :=
  (isolated_generator A.eqn A.sys A.mcm k A.bounds A.res).symm

namespace Unmarked
variable {A G} (i : A.Unmarked G)

theorem isolated_zero (h : Isolated R) :
    Subsingleton (COS.H (full ((C R M).data k)) (-1)) ∧ i.postnikov = {0} := by
  letI := A.isolated_iff.mp h
  exact ⟨i.read.finite_odd,i.read.finite_line⟩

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



theorem isolated_mark (h : Isolated R) :
    i.corresponds j φ := by
  letI := A.isolated_iff.mp h
  exact i.read.finite_pair j.read φ

include j iw roots cos in
theorem isolated_lift (h : Isolated R) :
    fullOver ((C R M).data k) ((C U N).data k) φ :=
  (i.higher j iw roots cos φ).mpr (i.isolated_mark j φ h)

#print axioms isolated_zero
#print axioms isolated_mark
#print axioms isolated_lift
end Unmarked
#print axioms isolated_iff
end Order
end HigherReconstruction.PeifferBar.Adjoined.Modifying

