import HigherReconstruction.IXGenerated
import HigherReconstruction.PeifferContactRead

/-!
# From ordinary cyclic equality to the actual residue point; restoration only after §3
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



open ResidueDual.Node.Chart
variable [CharZero k] {I J' : Type u}
  [Fintype I] [Fintype J'] [DecidableEq I] [DecidableEq J']
  (E : Equation k I R) (F : Equation k J' U) (m : Morse k)
  {ρ : Cat.Rep k R x.world.O} {σ : Cat.Rep k U y.world.O}
  (g : ρ.Geometry x.world.G x.residue)
  (h : σ.Geometry y.world.G y.residue)
  {P : PointRecovery.Morita.Hoch.Panels.{u,u,u+1} k}
  (p : Cat.SplitFrame P (E.split m) x.world x.residue)
  (q : Cat.SplitFrame P (F.split m) y.world y.residue)

set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 260000

include roots cos g h p q in
theorem read_point :
    i.corresponds j φ ↔ fullOver ((C R M).data k) ((C U N).data k) φ ∧
      Nonempty (Cat.Path x.world y.world) ∧
      Nonempty (Cat.Path (Cat.closedWorld x.world x.residue)
        (Cat.closedWorld y.world y.residue)) ∧ E.ReadPoint F m := by
  have d := i.categories K iw j roots cos φ x y
  constructor
  · intro eq
    have a := d.mp eq
    exact ⟨a.1,a.2,E.read_full F m p q g h roots (Classical.choice a.2)⟩
  · intro v
    exact d.mpr ⟨v.1,v.2.1⟩

include roots cos g h p q in
theorem restore (s : E.ReadPoint F m → E.ResidualContact F m) :
    i.corresponds j φ ↔ fullOver ((C R M).data k) ((C U N).data k) φ ∧
      Nonempty (Cat.Path x.world y.world) ∧ E.ReadPoint F m ∧
      Fintype.card (E.pairIndex m) = Fintype.card (F.pairIndex m) ∧
      Characteristic.K.HExt.Polar.Contact E.F F.F ∧ Nonempty (R ≃ₐ[k] U) := by
  constructor
  · intro eq
    have d := (i.read_point K iw j roots cos φ x y E F m g h p q).mp eq
    have z := d.2.2.2
    exact ⟨d.1,d.2.1,z,E.finish F m roots A.dim B.dim z (s z)⟩
  · intro v
    exact (i.higher j iw roots cos φ).mp v.1

#print axioms read_point
#print axioms restore
end Unmarked
end Order

end HigherReconstruction.PeifferBar.Adjoined.Modifying

