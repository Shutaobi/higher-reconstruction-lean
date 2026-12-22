import HigherReconstruction.IXPoint
import HigherReconstruction.NBRoot
import HigherReconstruction.JMPhysical

/-!
# §5.3 arbitrary NCCR: fixed φ through marked zigzag and the chosen Program
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic
open D5Contact.Formal.Geometry IsLocalRing

set_option maxRecDepth 6200
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 65000
variable {k R M : Type} [Field k] [CommRing R] [Algebra k R]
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
  (K : Cat.Perfect.{0,1} k) (iw : NCCR.IW.Criterion k)
  [IsEmpty (Corner R M)]

variable {U N : Type} [CommRing U] [Algebra k U] [IsLocalRing U]
  [IsNoetherianRing U] [IsDomain U] [AddCommGroup N] [Module U N]
  [Module.Finite U N] [Module k N] [IsScalarTower k U N]
  [IsAdicComplete (maximalIdeal U) U] {B : Order k U N}
  [Algebra k B.S] [Module B.S N] [IsScalarTower k B.S U]
  [IsScalarTower B.S U N] [IsScalarTower k B.S N] {J : B.Model}
  (j : B.Unmarked J)
  [IsEmpty (Corner U N)]
  (cos : letI := A.active; COS.HasEnvelope i.transfer.M i.transfer.m)
  (φ : (C R M).A k ≃ₐ[k] (C U N).A k)

  (x : i.Realized K iw) (y : j.Realized K iw)



open ResidueDual.Node.Chart
variable [CharZero k] {I J' : Type}
  [Fintype I] [Fintype J'] [DecidableEq I] [DecidableEq J']
  (E : Equation k I R) (F : Equation k J' U) (m : Morse k)
  {ρ : Cat.Rep k R x.world.O} {σ : Cat.Rep k U y.world.O}
  (g : ρ.Geometry x.world.G x.residue)
  (h : σ.Geometry y.world.G y.residue)
  {P : PointRecovery.Morita.Hoch.Panels.{0,0,1} k}
  (p : Cat.SplitFrame P (E.split m) x.world x.residue)
  (q : Cat.SplitFrame P (F.split m) y.world y.residue)

set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 260000

open Characteristic.K Characteristic.K.HExt.Polar PrimeGrowth
open Characteristic.K.HExt Characteristic.K.HExt.Unary Characteristic.K.HExt.Unary.Monomial
open Characteristic.K.HExt.Unary.Monomial.Graph.Angular
open ContactDescent.Small ContactDescent.Small.Bridge
open OddRoof OddRoof.Taylor.Prism OddRoof.Taylor.Prism.LinearRoof
open LaurentRoof DiscChart.Weight PolyComparison
open ContactFormal.HKR.CF.Laurent.Angle
open PolyComparison.Flow

universe z
open OneWidth
variable {k' : Type} [Field k'] [CharZero k']
  {Z : Type z} [Field Z] [LinearOrder Z]
  {T : Palette k' (E.split m).normalized.residual}
  (A₀ : Program Z T)
  (U' : Palette k' (F.split m).normalized.residual)
  (ch : Moser.AffineZariski.ChevalleyOpen k)
  (nul : Moser.InverseLimit.AffineNullstellensatz k)
  (H : E.Selector F m (A₀.geometry.family T) (A₀.geometry.family U'))
  (graph : Graph.COS41.{0,0} k')
  (dr : (E.split m).normalized.o.isSome = true →
    DRComponentInput k' (E.split m).normalized.residual)
  (ext : DR214 T (index (E.split m).normalized.residual) (width (E.split m).normalized.residual))
  (dr' : DR22 T (index (E.split m).normalized.residual) (width (E.split m).normalized.residual))
  (d : (A₀.series (index (E.split m).normalized.residual) (hw (E.split m).normalized.residual)).DG (index (E.split m).normalized.residual))

include cos g h p q ch nul H graph dr ext dr' d in
/-- Only the first factor carries the prescribed marking. The point chart
comes from that same map, but the final base isomorphism is existential. -/
theorem restore_program :
    i.corresponds j φ ↔ fullOver ((C R M).data k) ((C U N).data k) φ ∧
      Nonempty (Cat.Path x.world y.world) ∧
      Nonempty (Cat.Path (Cat.closedWorld x.world x.residue)
        (Cat.closedWorld y.world y.residue)) ∧ E.ReadPoint F m ∧
      Fintype.card (E.pairIndex m) = Fintype.card (F.pairIndex m) ∧
      Characteristic.K.HExt.Polar.Contact E.F F.F ∧ Nonempty (R ≃ₐ[k] U) := by
  constructor
  · intro eq
    have t := (i.read_point K iw j (rootCondition nul) cos φ x y E F m g h p q).mp eq
    have r := E.program_residual F m A₀ U' H ch nul graph dr ext dr' d t.2.2.2
    exact ⟨t.1,t.2.1,t.2.2.1,t.2.2.2,
      E.finish F m (rootCondition nul) A.dim B.dim t.2.2.2 r⟩
  · intro v
    exact (i.higher j iw (rootCondition nul) cos φ).mp v.1

#print axioms restore_program
end Unmarked
end Order
end HigherReconstruction.PeifferBar.Adjoined.Modifying

