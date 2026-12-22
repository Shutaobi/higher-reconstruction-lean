import HigherReconstruction.IXPoint
import HigherReconstruction.JNOrder

/-!
# The two comparisons required by a general NCCR, on one actual factorization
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

open ResidueDual.Node.Chart
variable [CharZero k] [IsEmpty (Corner R M)] {I : Type} [Fintype I] [DecidableEq I]
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 310000

/-- No original VdB/Ginzburg arrow is used for §5.3. The Γ(M) and Γ(k)
objects are selected in the *same* enhancement as the Booth map. -/
structure NCCRLeg (K : Cat.Perfect.{0,1} k) (iw : NCCR.IW.Criterion k)
    (E : Equation k I R) (m : Morse k) (P : PointRecovery.Morita.Hoch.Panels.{0,0,1} k) where
  bridge : A.Unmarked G
  realized : bridge.Realized K iw
  rep : Cat.Rep k R realized.world.O
  point : rep.Geometry realized.world.G realized.residue
  split : Cat.SplitFrame P (E.split m) realized.world realized.residue

namespace NCCRLeg
variable {A G} {K : Cat.Perfect.{0,1} k} {iw : NCCR.IW.Criterion k}
  {E : Equation k I R} {m : Morse k} {P : PointRecovery.Morita.Hoch.Panels.{0,0,1} k}
  (x : NCCRLeg A G K iw E m P)

def envelope : Prop :=
  letI := A.active
  COS.HasEnvelope x.bridge.transfer.M x.bridge.transfer.m

theorem generated :
    letI := A.nonzero
    letI := A.active
    x.realized.sg.G.Generator (x.realized.Γ M) :=
  x.bridge.generator K iw x.realized

#print axioms envelope
#print axioms generated
end NCCRLeg
end Order
end HigherReconstruction.PeifferBar.Adjoined.Modifying

namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open FiniteQuotient FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic
open D5Contact.Formal.Geometry IsLocalRing ResidueDual.Node.Chart OneCurve.Four
variable {I k R M : Type} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Fintype I] [IsLocalRing R] [IsDomain R]
  {E : Equation k I R}
set_option maxRecDepth 7000
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 155000
local notation "S₄" => MvPowerSeries I k

open HHPrimitive COS Periodic FiniteQuotient.Standard
open HHBarMap HHBarMap.DGSide PeriodFold Fibre.MF PeifferLinear PeifferBridge TwoTerm
attribute [local instance] Period.totalRing Period.totalAlg Period.totalModule
  Period.foldRing Period.foldAlg Period.foldModule
set_option maxRecDepth 16000
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 360000
variable [CharZero k] [DecidableEq I]
  [IsAdicComplete (maximalIdeal R) R] [Module k M] [IsScalarTower k R M]
  (X : NCCRData E M)
  (K : Cat.Perfect.{0,1} k) (iw : NCCR.IW.Criterion k)
  (m : Morse k) (P : PointRecovery.Morita.Hoch.Panels.{0,0,1} k)
namespace NCCRData

/-- All further comparisons are indexed by the one given E and M. -/
abbrev Side :=
    letI := noetherian E
    letI := X.finite
    letI := X.noFree
    let A := X.order
    letI : Algebra k A.S := X.coeff
    letI : IsScalarTower k A.S R := X.base
    letI : Module A.S M := X.action
    letI : IsScalarTower A.S R M := X.tower
    letI : IsScalarTower k A.S M := X.scalar
    Order.NCCRLeg A X.model K iw E m P

#print axioms Side
end NCCRData
end HigherReconstruction.PeifferBar.Adjoined.Modifying

