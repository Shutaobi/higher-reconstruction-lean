import HigherReconstruction.HRMarkedOriginalWideOrderedSelection31

/-! The actual finite-coefficient once selection: retain its L, with
its upstairs odd witness, for the original field descent. No map from
the real coefficient field into the original field is needed. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Chart.Equation
open Characteristic.K Characteristic.K.HExt.Polar PrimeGrowth
open Characteristic.K.HExt Characteristic.K.HExt.Unary Characteristic.K.HExt.Unary.Monomial
open Characteristic.K.HExt.Unary.Monomial.Graph.Angular
open ContactDescent.Small ContactDescent.Small.Bridge
open OddRoof OddRoof.Taylor.Prism OddRoof.Taylor.Prism.LinearRoof
open LaurentRoof DiscChart.Weight PolyComparison PolyComparison.Flow
open ContactFormal.HKR.CF.Laurent.Angle Motion Motion.Stokes.Configuration
open OneWidth Characteristic.Unfold
universe z
variable {k k' l I J R S : Type} [Field k] [CharZero k] [Field k'] [CharZero k']
  [Field l] [CharZero l] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  (E : Equation k I R) (F : Equation k J S) (M : Morse k)
  {K : Type z} [Field K] [LinearOrder K]
variable (μ : Star.Analytic K l) (scalar : l →+* k')
  (law : Unsuspend.PropositionA5 μ (E.orderA5 M) (E.orderedA5 M l))
  (U : Palette k' (F.split M).normalized.residual)
  (B : Core (k':=k') k) (r : E.ReadPoint F M)
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 6800

theorem originalWideOrderedRetainedLink31
    (ch : Moser.AffineZariski.ChevalleyOpen k)
    (nul : Moser.InverseLimit.AffineNullstellensatz k)
    (cos : Graph.COS41.{0,0} k')
    (dr : (E.split M).normalized.o.isSome = true →
      DRComponentInput k' (E.split M).normalized.residual) :
    let C := E.originalWideOrderedProgram31 M μ scalar
    let x := (E.originalWideOrderedSelector31 F M μ scalar law U B r).once ch nul r
    Linked (E.orderedA5 M k') U
      ((C.geometry.family (E.orderedA5 M k')).actual x.f) ((C.geometry.family U).actual x.g)
      (width (E.split M).normalized.residual : ℤ) x.L ∧
    ((E.split M).normalized.o.isSome = true →
      ∃ t, Signed (E.orderedA5 M k') U
        ((C.geometry.family (E.orderedA5 M k')).actual x.f) ((C.geometry.family U).actual x.g)
        (width (E.split M).normalized.residual : ℤ) t ∧ downstairs t = x.L) := by
  exact (E.track F M (E.originalWideOrderedProgram31 M μ scalar) U B ch nul cos dr
    (E.originalWideOrderedTest31 M μ scalar law) r).2.2.2

#print axioms originalWideOrderedRetainedLink31
end HigherReconstruction.ResidueDual.Node.Chart.Equation
