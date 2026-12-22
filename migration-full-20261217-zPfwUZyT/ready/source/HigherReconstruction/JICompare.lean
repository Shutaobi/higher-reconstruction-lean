import HigherReconstruction.JILeg
import HigherReconstruction.JHEnd

/-!
# §7.4 the only comparison inputs left at the actual four-variable equation
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four
open FiniteQuotient FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic
open D5Contact.Formal.Geometry IsLocalRing ResidueDual.Node.Chart
variable {I k R M : Type} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] (E : Equation k I R)
set_option maxRecDepth 6000
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 140000
local notation "S₄" => MvPowerSeries I k

open HHPrimitive COS Periodic FiniteQuotient.Standard
open PCDual PCDual.Joint PCDual.Ordinary PCDual.Handoff PCDual.GZ.Jacobi
open Moser.AffineZariski
open Moser.InverseLimit (AffineNullstellensatz)
open HHBarMap HHBarMap.DGSide PeriodFold Fibre.MF PeifferLinear PeifferBridge TwoTerm
attribute [local instance] Period.totalRing Period.totalAlg Period.totalModule
  Period.foldRing Period.foldAlg Period.foldModule
set_option maxRecDepth 16000
set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 360000
variable [CharZero k] [Fintype I] [DecidableEq I] [IsLocalRing R] [IsDomain R]
  [IsAdicComplete (maximalIdeal R) R] [Module k M] [IsScalarTower k R M]
  {E} (X : Evidence E M) (t : IW223.{0})
  (K : Cat.Perfect.{0,1} k) (iw : NCCR.IW.Criterion k)
  (m : Morse k) (P : PointRecovery.Morita.Hoch.Panels.{0,0,1} k)
namespace Evidence

/-- The S-actions, H⁰ comparison, chosen matrix factorization and
Morse frame are indexed by one E and one M. Only the remaining
comparison data are supplied, not another abstract order. -/
abbrev Comparisons :=
  letI := noetherian E
  letI := X.input.finite
  letI := X.input.noFree
  let A := X.order t
  letI : Algebra k A.S := X.input.coeff
  letI : IsScalarTower k A.S R := X.input.base
  letI : Module A.S M := X.input.action
  letI : IsScalarTower A.S R M := X.input.tower
  letI : IsScalarTower k A.S M := X.input.scalar
  Order.Leg A (X.model t) K iw E m P

#print axioms Comparisons
end Evidence
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four

