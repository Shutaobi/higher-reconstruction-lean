import HigherReconstruction.JNActual
import HigherReconstruction.DiagonalOrderedSupportedJoin

/-!
# §5.3 with fixed φ using the ordered source and scalar-extended A.5 law

Use the point recovery of the given full path restricted to its own
residue supports. No new unrelated supported equivalence is supplied
to recompute the contact comparison.
-/
noncomputable section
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

variable {I' U N : Type} [CommRing U] [Algebra k U] [IsLocalRing U] [IsDomain U]
    [AddCommGroup N] [Module U N] [Module k N] [IsScalarTower k U N]
    [IsAdicComplete (maximalIdeal U) U] [Fintype I'] [DecidableEq I']
    {F : Equation k I' U} (Y : NCCRData F N)
    (φ : (C R M).A k ≃ₐ[k] (C U N).A k)
    (x : X.Side K iw m P) (y : Y.Side K iw m P)
    (cos :
      letI := noetherian E
      letI := X.finite
      letI := X.noFree
      let A := X.order
      letI : Algebra k A.S := X.coeff
      letI : IsScalarTower k A.S R := X.base
      letI : Module A.S M := X.action
      letI : IsScalarTower A.S R M := X.tower
      letI : IsScalarTower k A.S M := X.scalar
      x.envelope)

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
variable {l : Type} [Field l] [CharZero l] {k' : Type} [Field k'] [CharZero k']
  {Z : Type z} [Field Z] [LinearOrder Z]
  (μ : Star.Analytic Z l)
  (scalar : l →+* k')
  (realLaw : Motion.Stokes.Configuration.Unsuspend.PropositionA5 μ (E.orderA5 m) (E.orderedA5 m l))
  (target : Palette k' (F.split m).normalized.residual)
  (ch : Moser.AffineZariski.ChevalleyOpen k)
  (nul : Moser.InverseLimit.AffineNullstellensatz k)
  (D : ResidueDual.Node.Chart.Core (k':=k') k)
  (graph : Graph.COS41.{0,0} k')
  (dr : (E.split m).normalized.o.isSome = true →
    DRComponentInput k' (E.split m).normalized.residual)
  (dr' : DR22 (E.orderedA5 m k') (E.orderA5 m) (width (E.split m).normalized.residual))

include cos ch nul D graph dr scalar realLaw target dr' in
/-- The zigzag induces the given φ, even when the two provisional Booth
identifications were not initially marked. The last isomorphism is of
the two base algebras: we do not claim it induces φ. -/
theorem from_ordered_real :
    letI := noetherian E
    letI := X.finite
    letI := X.noFree
    let A := X.order
    letI : Algebra k A.S := X.coeff
    letI : IsScalarTower k A.S R := X.base
    letI : Module A.S M := X.action
    letI : IsScalarTower A.S R M := X.tower
    letI : IsScalarTower k A.S M := X.scalar
    letI := noetherian F
    letI := Y.finite
    letI := Y.noFree
    let B := Y.order
    letI : Algebra k B.S := Y.coeff
    letI : IsScalarTower k B.S U := Y.base
    letI : Module B.S N := Y.action
    letI : IsScalarTower B.S U N := Y.tower
    letI : IsScalarTower k B.S N := Y.scalar
    (fullOver ((C R M).data k) ((C U N).data k) φ ↔
      windowOver ((C R M).data k) ((C U N).data k) φ) ∧
    (fullOver ((C R M).data k) ((C U N).data k) φ ↔ x.bridge.corresponds y.bridge φ) ∧
    (x.bridge.corresponds y.bridge φ →
      Nonempty (Cat.Path x.realized.world y.realized.world) ∧
      Nonempty (Cat.Path (Cat.closedWorld x.realized.world x.realized.residue)
        (Cat.closedWorld y.realized.world y.realized.residue)) ∧
      E.ReadPoint F m ∧
      Fintype.card (E.pairIndex m) = Fintype.card (F.pairIndex m) ∧
      Characteristic.K.HExt.Polar.Contact E.F F.F ∧ Nonempty (R ≃ₐ[k] U)) := by
  letI := noetherian E
  letI := X.finite
  letI := X.noFree
  let A := X.order
  letI : Algebra k A.S := X.coeff
  letI : IsScalarTower k A.S R := X.base
  letI : Module A.S M := X.action
  letI : IsScalarTower A.S R M := X.tower
  letI : IsScalarTower k A.S M := X.scalar
  letI := noetherian F
  letI := Y.finite
  letI := Y.noFree
  let B := Y.order
  letI : Algebra k B.S := Y.coeff
  letI : IsScalarTower k B.S U := Y.base
  letI : Module B.S N := Y.action
  letI : IsScalarTower B.S U N := Y.tower
  letI : IsScalarTower k B.S N := Y.scalar
  have z := X.fixed Y φ x.bridge y.bridge iw (rootCondition nul) cos
  refine ⟨z.1,z.2,fun t => ?_⟩
  have b := (x.bridge.read_point K iw y.bridge (rootCondition nul) cos φ x.realized y.realized
    E F m x.point y.point x.split y.split).mp t
  have r := b.2.2.2
  have c := E.from_ordered_real F m μ scalar realLaw D ch nul target graph dr dr' r
  exact ⟨b.2.1,b.2.2.1,r,E.finish F m (rootCondition nul) A.dim B.dim r c⟩

#print axioms from_ordered_real
end NCCRData
end HigherReconstruction.PeifferBar.Adjoined.Modifying

