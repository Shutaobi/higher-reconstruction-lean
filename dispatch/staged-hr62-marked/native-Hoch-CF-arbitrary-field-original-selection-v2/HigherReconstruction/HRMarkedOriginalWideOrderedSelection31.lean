import HigherReconstruction.DiagonalOrderedSupportedJoin

/-! Keep the original field distinct from the coefficient field of the
actual ordered CF program. The same selector will supply the single
point of finite-coefficient comparison used by descent. -/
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

abbrev originalWideOrderedProgram31 :=
  Cubic.selected (μ.changeScalar scalar) (E.orderA5 M) (E.orderedA5 M k')

include law in
theorem originalWideOrderedTest31 : Ordinary.Test (E.originalWideOrderedProgram31 M μ scalar) :=
  (Ordinary.test_iff _).mpr
    ((polynomial_iff (μ.changeScalar scalar) (E.orderA5 M) (E.orderedA5 M k')).mp
      (Unsuspend.Scalar.measured_A5_change (E.orderA5 M) scalar μ law))

def originalWideOrderedSelector31 :=
  E.for_direct F M (E.originalWideOrderedProgram31 M μ scalar) U
    (E.originalWideOrderedTest31 M μ scalar law) r B

#print axioms originalWideOrderedTest31
#print axioms originalWideOrderedSelector31
end HigherReconstruction.ResidueDual.Node.Chart.Equation
