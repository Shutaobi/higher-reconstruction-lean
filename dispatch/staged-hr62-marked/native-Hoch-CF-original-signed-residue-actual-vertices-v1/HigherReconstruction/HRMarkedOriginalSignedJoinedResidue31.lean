import HigherReconstruction.HRMarkedOriginalSignedSelectedAngular31
import HigherReconstruction.HRMarkedOriginalSelectedLinkedVertices31

/-! One provenance theorem from the original supported singularities
to their selected, genuinely joined CF vertices and residual contact.
It does not assert a stable ring equivalence or close other inputs. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Chart.Equation
open Characteristic.K Characteristic.K.HExt.Polar
open Characteristic.K.HExt Characteristic.K.HExt.Unary Characteristic.K.HExt.Unary.Monomial
open Characteristic.K.HExt.Unary.Monomial.Graph.Angular
open ContactDescent.Small ContactDescent.Small.Bridge
open OddRoof OddRoof.Taylor.Prism OddRoof.Taylor.Prism.LinearRoof
open LaurentRoof DiscChart.Weight PolyComparison PolyComparison.Flow
open ContactFormal.HKR.CF.Laurent.Angle Motion Motion.Stokes.Configuration
open ResidueDual.Node.Chart (fixedLabels)
open ResidueDual.Node.Chart.OneWidth
open PointRecovery.Morita
open HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
universe z
variable {k l I J R S : Type} [Field k] [CharZero k] [Field l] [CharZero l]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  [IsLocalRing R] [IsLocalRing S]
  (E : Equation k I R) (F : Equation k J S) (M : Morse k)
  {K : Type z} [Field K] [LinearOrder K] {X : Singularity k R} {Y : Singularity k S}

private abbrev leftResidual31 := (E.split M).normalized
private abbrev rightResidual31 := (F.split M).normalized

set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 7000

theorem originalSignedJoinedResidue31
    (μ : Star.Analytic K l) (scalar : l →+* k)
    (cf : Unsuspend.PropositionA5 μ (fixedLabels (leftResidual31 E M).residual)
      ((leftResidual31 E M).ordered l))
    (P' : Palette k (rightResidual31 F M).residual)
    (existsModel : Existence k (leftResidual31 E M).residual)
    (along : Along k (leftResidual31 E M).residual (rightResidual31 F M).residual)
    (cmp : Uniqueness.{0,0} k) (cos : Graph.COS41.{0,0} k)
    (dr : (leftResidual31 E M).o.isSome = true → DRComponentInput k (leftResidual31 E M).residual)
    (dr' : DR22 ((leftResidual31 E M).ordered k) (fixedLabels (leftResidual31 E M).residual)
      (width (leftResidual31 E M).residual))
    (sq : (E.split M).o.isSome = true ∨ (F.split M).o.isSome = true → ∃ a : k, a*a = -1)
    (U : Singularity.Comparison (E.split M) (E.chart M) X)
    (V : Singularity.Comparison (F.split M) (F.chart M) Y)
    (H : Hoch.Standard.{0,0} k) (p : OnPerfect X.supported Y.supported) :
    let A := leftResidual31 E M
    let B := rightResidual31 F M
    let Q := A.selectedOrderedComparison31 μ scalar cf dr'
    E.ReadPoint F M ∧
      ∃ L : Unary.Strict (evenWeights k A.residual) (evenWeights k B.residual),
        Joined (A.ordered k) .even (width A.residual : ℤ)
          (Q.vertex (HigherReconstruction.OddRoof.DiscChart.Weight.source A.h))
          (Q.vertex (HigherReconstruction.OddRoof.DiscChart.Weight.source (normalized L B.h))) ∧
        (A.o.isSome = true → ∃ T, Signed (A.ordered k) P'
          (((Stokes.Configuration.family (μ.changeScalar scalar)).family (A.ordered k)).actual A.h)
          (((Stokes.Configuration.family (μ.changeScalar scalar)).family P').actual B.h)
          (width A.residual : ℤ) T ∧ downstairs T = L) ∧
        E.ResidualContact F M := by
  obtain ⟨r,q⟩ := E.originalSignedSelectedAngularLink31 F M μ scalar cf P' existsModel along cmp cos dr sq U V H p
  exact ⟨r,(leftResidual31 E M).originalSelectedAngularLink_joinedVertices31 (rightResidual31 F M)
    μ scalar cf dr' P' q⟩

#print axioms originalSignedJoinedResidue31
end HigherReconstruction.ResidueDual.Node.Chart.Equation
