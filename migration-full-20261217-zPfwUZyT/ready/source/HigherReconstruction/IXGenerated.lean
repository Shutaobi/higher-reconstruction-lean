import HigherReconstruction.IWWindow
import HigherReconstruction.PeifferOrdEnhanced

/-!
# The fixed-φ lift yields a path of the full singularity enhancements on the same Booth data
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
  (K : Cat.Perfect.{u,u+1} k) (iw : NCCR.IW.Criterion k)
  [IsEmpty (Corner R M)]

abbrev Realized :=
  letI := A.nonzero
  letI := A.active
  Geometric K (A.ordinary iw i.comparisons)

namespace Realized
variable {i K iw}
abbrev world (x : i.Realized K iw) :=
  letI := A.nonzero
  letI := A.active
  x.sg
abbrev residue (x : i.Realized K iw) :=
  letI := A.nonzero
  letI := A.active
  x.Γ (R ⧸ maximalIdeal R)
end Realized

theorem generator (x : i.Realized K iw) :
    letI := A.nonzero
    letI := A.active
    x.sg.G.Generator (x.Γ M) := by
  letI := A.nonzero
  letI := A.active
  exact x.generates

variable {U N : Type u} [CommRing U] [Algebra k U] [IsLocalRing U]
  [IsNoetherianRing U] [IsDomain U] [AddCommGroup N] [Module U N]
  [Module.Finite U N] [Module k N] [IsScalarTower k U N]
  [IsAdicComplete (maximalIdeal U) U] {B : Order k U N}
  [Algebra k B.S] [Module B.S N] [IsScalarTower k B.S U]
  [IsScalarTower B.S U N] [IsScalarTower k B.S N] {J : B.Model}
  (j : B.Unmarked J)
  [IsEmpty (Corner U N)] (roots : Block.RootCondition k)
  (cos : letI := A.active; COS.HasEnvelope i.transfer.M i.transfer.m)
  (φ : (C R M).A k ≃ₐ[k] (C U N).A k)

  (x : i.Realized K iw) (y : j.Realized K iw)

def corresponds : Prop :=
  ((Standard.target k A.locus.generator A.res).chart.intrinsic
    (Standard.target k B.locus.generator B.res).chart φ).change.transportEquiv '' i.postnikov =
      j.postnikov

theorem same_arrow (h : fullOver ((C R M).data k) ((C U N).data k) φ) :
    Nonempty (Cat.Path x.world y.world) := by
  letI := A.nonzero
  letI := B.nonzero
  letI := A.active
  letI := B.active
  exact x.enhanced.full_path y.enhanced h

include cos roots in
theorem categories :
    i.corresponds j φ ↔ fullOver ((C R M).data k) ((C U N).data k) φ ∧ Nonempty (Cat.Path x.world y.world) := by
  have f := i.higher j iw roots cos φ
  exact ⟨fun h => ⟨f.mpr h,i.same_arrow K iw j φ x y (f.mpr h)⟩,fun h => f.mp h.1⟩

#print axioms Realized
#print axioms Realized.world
#print axioms Realized.residue
#print axioms generator
#print axioms same_arrow
#print axioms categories
end Unmarked
end Order

end HigherReconstruction.PeifferBar.Adjoined.Modifying

