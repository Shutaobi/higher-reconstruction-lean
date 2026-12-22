import HigherReconstruction.JCLift
import HigherReconstruction.IXPoint

/-!
# Single-curve comparison through the full and residue worlds on the given enhancements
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

open PCDual PCDual.Joint PCDual.Ordinary PCDual.Handoff PCDual.GZ.Jacobi
open Moser.AffineZariski
open Moser.InverseLimit (AffineNullstellensatz)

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

  (x : i.Realized K iw) (y : j.Realized K iw)




variable [CharZero k] (φ : Stable R M ≃ₐ[k] Stable U N)
  (ch : ChevalleyOpen k) (nul : AffineNullstellensatz k)
  (brown : ¬ Isolated R → Single.Listed k (Stable R M))
  (a : ¬ Isolated R → FullPresentation M A.res)
  (b : ¬ Isolated U → FullPresentation N B.res)

open ResidueDual.Node.Chart
variable {I J' : Type}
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


include cos g h p q ch nul brown a b in
theorem read_curve :
    (Isolated R ↔ Isolated U) ∧
    (fullOver ((C R M).data k) ((C U N).data k) (OneCurve.stated φ) ↔
        i.corresponds j (OneCurve.stated φ)) ∧
    (∃ ψ : (C R M).A k ≃ₐ[k] (C U N).A k, OneCurve.Origin φ ψ ∧
      fullOver ((C R M).data k) ((C U N).data k) ψ ∧ i.corresponds j ψ) ∧
    Nonempty (Cat.Path x.world y.world) ∧
    Nonempty (Cat.Path (Cat.closedWorld x.world x.residue) (Cat.closedWorld y.world y.residue)) ∧
    E.ReadPoint F m := by
  have z := i.choose_lift j iw cos φ ch nul brown a b
  let ψ := z.choose
  have t := z.choose_spec
  have r := (i.read_point K iw j (rootCondition nul) cos ψ x y E F m g h p q).mp t.2.2
  exact ⟨OneCurve.shared A B φ,i.marked j iw cos φ nul,
    ⟨ψ,t.2.1,t.1,t.2.2⟩,r.2⟩

#print axioms read_curve
end Unmarked
end Order
end HigherReconstruction.PeifferBar.Adjoined.Modifying

