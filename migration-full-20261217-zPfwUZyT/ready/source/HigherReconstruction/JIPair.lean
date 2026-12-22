import HigherReconstruction.JILeg

/-!
# §7.4 retaining the specified-map obstruction on the geometric comparison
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
open ResidueDual.Node.Chart
variable [CharZero k] [IsEmpty (Corner R M)] {I : Type} [Fintype I] [DecidableEq I]
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 310000

namespace Leg
variable {A G} {K : Cat.Perfect.{0,1} k} {iw : NCCR.IW.Criterion k}
  {E : Equation k I R} {m : Morse k} {P : PointRecovery.Morita.Hoch.Panels.{0,0,1} k}
  (x : Leg A G K iw E m P)
  {U N : Type} [CommRing U] [Algebra k U] [IsLocalRing U]
  [IsNoetherianRing U] [IsDomain U] [AddCommGroup N] [Module U N]
  [Module.Finite U N] [Module k N] [IsScalarTower k U N]
  [IsAdicComplete (maximalIdeal U) U] {B : Order k U N}
  [Algebra k B.S] [Module B.S N] [IsScalarTower k B.S U]
  [IsScalarTower B.S U N] [IsScalarTower k B.S N] {J : B.Model}
  [IsEmpty (Corner U N)] {I' : Type} [Fintype I'] [DecidableEq I']
  {F : Equation k I' U} (y : Leg B J K iw F m P)
  (φ : Stable R M ≃ₐ[k] Stable U N)

/-- An independent map criterion and the lift that is actually used
to reach the point. The lift may induce some ψ other than φ. -/
def Maps : Prop :=
  (fullOver ((C R M).data k) ((C U N).data k) (OneCurve.stated φ) ↔
    x.bridge.corresponds y.bridge (OneCurve.stated φ)) ∧
  ∃ ψ : (C R M).A k ≃ₐ[k] (C U N).A k, OneCurve.Origin φ ψ ∧
    fullOver ((C R M).data k) ((C U N).data k) ψ ∧ x.bridge.corresponds y.bridge ψ

variable (cos : x.envelope) (ch : ChevalleyOpen k) (nul : AffineNullstellensatz k)
    (brown : ¬ Isolated R → Single.Listed k (Stable R M))

include cos ch nul brown in
theorem read :
    (Isolated R ↔ Isolated U) ∧ x.Maps y φ ∧
    Nonempty (Cat.Path x.realized.world y.realized.world) ∧
    Nonempty (Cat.Path (Cat.closedWorld x.realized.world x.realized.residue)
      (Cat.closedWorld y.realized.world y.realized.residue)) ∧ E.ReadPoint F m := by
  have w := x.bridge.read_curve K iw y.bridge cos x.realized y.realized φ ch nul brown
    (fun n => (x.original n).full A.res) (fun n => (y.original n).full B.res)
    E F m x.point y.point x.split y.split
  exact ⟨w.1,⟨w.2.1,w.2.2.1⟩,w.2.2.2⟩

include cos ch nul brown in
theorem reconstruct (s : E.ReadPoint F m → E.ResidualContact F m) :
    (Isolated R ↔ Isolated U) ∧ x.Maps y φ ∧
    Nonempty (Cat.Path x.realized.world y.realized.world) ∧
    E.ReadPoint F m ∧
    Fintype.card (E.pairIndex m) = Fintype.card (F.pairIndex m) ∧
    Characteristic.K.HExt.Polar.Contact E.F F.F ∧ Nonempty (R ≃ₐ[k] U) := by
  have w := x.bridge.reconstruct_literal K iw y.bridge cos x.realized y.realized φ ch nul brown
    x.original y.original E F m x.point y.point x.split y.split s
  exact ⟨w.1,⟨w.2.1,w.2.2.1⟩,w.2.2.2⟩

#print axioms Maps
#print axioms read
#print axioms reconstruct
end Leg
end Order
end HigherReconstruction.PeifferBar.Adjoined.Modifying

