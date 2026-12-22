import HigherReconstruction.JILeg
import HigherReconstruction.JKOriginal

/-!
# §7.4 actual two-vertex marked model input in place of arbitrary original presentations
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

/-- The comparison data on just one side. Its original arrow is
conditional on the non-isolated case; it is not a comparison between
two different rings. The exact same enhancement is used both for the
image of M and for the residue point. -/
structure MarkedLeg (K : Cat.Perfect.{0,1} k) (iw : NCCR.IW.Criterion k)
    (E : Equation k I R) (m : Morse k) (P : PointRecovery.Morita.Hoch.Panels.{0,0,1} k) where
  bridge : A.Unmarked G
  original : ¬ Isolated R → OneCurve.Blocks.Provides M A.res
  realized : bridge.Realized K iw
  rep : Cat.Rep k R realized.world.O
  point : rep.Geometry realized.world.G realized.residue
  split : Cat.SplitFrame P (E.split m) realized.world realized.residue

namespace MarkedLeg
variable {A G} {K : Cat.Perfect.{0,1} k} {iw : NCCR.IW.Criterion k}
  {E : Equation k I R} {m : Morse k} {P : PointRecovery.Morita.Hoch.Panels.{0,0,1} k}
  (x : MarkedLeg A G K iw E m P)

/-- Only the source needs the COS envelope. -/
def envelope : Prop :=
  letI := A.active
  COS.HasEnvelope x.bridge.transfer.M x.bridge.transfer.m

/-- Isolatedness bypasses the original-model theorem. In the other branch
the listed ordinary algebra suffices to construct the sole augmentation
to which VdB's theorem is applied. -/
def install (nul : AffineNullstellensatz k)
    (brown : ¬ Isolated R → Single.Listed k (Stable R M)) :
    Leg A G K iw E m P where
  bridge := x.bridge
  original h := OneCurve.Blocks.original inferInstance A.res (rootCondition nul)
    (brown h) (x.original h)
  realized := x.realized
  rep := x.rep
  point := x.point
  split := x.split

#print axioms envelope
#print axioms install
end MarkedLeg
end Order
end HigherReconstruction.PeifferBar.Adjoined.Modifying

