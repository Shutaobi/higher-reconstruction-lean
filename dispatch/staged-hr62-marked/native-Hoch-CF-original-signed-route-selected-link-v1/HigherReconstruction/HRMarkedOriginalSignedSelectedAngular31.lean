import HigherReconstruction.HRMarkedOriginalSelectedAngular31
import HigherReconstruction.PeifferSignedAngular

/-! The selected angular witness from the original two supported
singularities. Retain the very same ReadPoint, Scala-extended selected
CF program, left ordered palette and the genuine signed right route. -/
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
  {K : Type z} [Field K] [LinearOrder K]
  {X : Singularity k R} {Y : Singularity k S}
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 7500

private abbrev selectedLeftData31 := (E.split M).normalized
private abbrev selectedRightData31 := (F.split M).normalized

theorem originalSignedSelectedAngularLink31
    (μ : Star.Analytic K l) (scalar : l →+* k)
    (cf : Unsuspend.PropositionA5 μ (fixedLabels (selectedLeftData31 E M).residual)
      ((selectedLeftData31 E M).ordered l))
    (P' : Palette k (selectedRightData31 F M).residual)
    (existsModel : Existence k (selectedLeftData31 E M).residual)
    (along : Along k (selectedLeftData31 E M).residual (selectedRightData31 F M).residual)
    (cmp : Uniqueness.{0,0} k)
    (cos : Graph.COS41.{0,0} k)
    (dr : (selectedLeftData31 E M).o.isSome = true →
      DRComponentInput k (selectedLeftData31 E M).residual)
    (sq : (E.split M).o.isSome = true ∨ (F.split M).o.isSome = true → ∃ a : k, a*a = -1)
    (U : Singularity.Comparison (E.split M) (E.chart M) X)
    (V : Singularity.Comparison (F.split M) (F.chart M) Y)
    (H : Hoch.Standard.{0,0} k) (p : OnPerfect X.supported Y.supported) :
    E.ReadPoint F M ∧
      AngularLink
        ((Stokes.Configuration.family (μ.changeScalar scalar)).family ((selectedLeftData31 E M).ordered k))
        ((Stokes.Configuration.family (μ.changeScalar scalar)).family P')
        (selectedLeftData31 E M).o.isSome (width (selectedLeftData31 E M).residual : ℤ)
        (selectedLeftData31 E M).h (selectedRightData31 F M).h := by
  have r : E.ReadPoint F M := E.read_signed F M sq U V H p
  have hRead : (selectedLeftData31 E M).Recovered (selectedRightData31 F M) := r
  exact ⟨r, (selectedLeftData31 E M).selectedOrderedAngularLink31 (selectedRightData31 F M)
    μ scalar cf P' existsModel along cmp cos dr hRead⟩

#print axioms originalSignedSelectedAngularLink31
end HigherReconstruction.ResidueDual.Node.Chart.Equation
