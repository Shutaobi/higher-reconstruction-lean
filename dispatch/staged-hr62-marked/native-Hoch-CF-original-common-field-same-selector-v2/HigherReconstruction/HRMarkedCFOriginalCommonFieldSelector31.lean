import HigherReconstruction.HRMarkedCFCommonCoefficientField31
import HigherReconstruction.HRMarkedOriginalWideOrderedDescent31

/-! Integrate the actual common field into the same original selected
contact descent. Core.change is proved by the actual left inclusion;
the only other Core inputs are the existing named A∞ statements.
The real measured μ and the same chart/selector remain unchanged. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Chart
open Characteristic.K Characteristic.K.HExt.Polar PrimeGrowth
open Characteristic.K.HExt Characteristic.K.HExt.Unary Characteristic.K.HExt.Unary.Monomial
open Characteristic.K.HExt.Unary.Monomial.Graph.Angular
open ContactDescent.Small ContactDescent.Small.Bridge
open OddRoof OddRoof.Taylor.Prism OddRoof.Taylor.Prism.LinearRoof
open LaurentRoof DiscChart.Weight PolyComparison PolyComparison.Flow
open ContactFormal.HKR.CF.Laurent.Angle Motion Motion.Stokes.Configuration
open OneWidth Characteristic.Unfold
universe z
variable {k l : Type} [Field k] [CharZero k] [Field l] [CharZero l]
set_option maxHeartbeats 1680000
set_option synthInstance.maxHeartbeats 185000
set_option maxRecDepth 6800

def originalCFCommonCore31 (D : CFCommonCoefficientField31 k l)
    (ex : Kadeishvili.{0,0} k) (crossing : Crossing.{0,0} k) (unique : Uniqueness.{0,0} D.L) :
    letI : CharZero D.L := cfCommonCoefficientField_charZero31 D
    Core (k':=D.L) k := by
  letI : CharZero D.L := cfCommonCoefficientField_charZero31 D
  exact ⟨cfCommonCoefficientField_universal31 D,ex,crossing,unique⟩

namespace Equation
variable {I J R S : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  (E : Equation k I R) (F : Equation k J S) (M : Morse k)
  {K : Type z} [Field K] [LinearOrder K]
  (μ : Star.Analytic K l)
  (law : Unsuspend.PropositionA5 μ (E.orderA5 M) (E.orderedA5 M l))

theorem originalWideOrderedDescendsCommonField31 (D : CFCommonCoefficientField31 k l)
    (ex : Kadeishvili.{0,0} k) (crossing : Crossing.{0,0} k) (unique : Uniqueness.{0,0} D.L)
    (r : E.ReadPoint F M) (ch : Moser.AffineZariski.ChevalleyOpen k)
    (nul : Moser.InverseLimit.AffineNullstellensatz k) :
    letI : CharZero D.L := cfCommonCoefficientField_charZero31 D
    ∀ (U : Palette D.L (F.split M).normalized.residual)
      (_cos : Graph.COS41.{0,0} D.L)
      (_dr : (E.split M).normalized.o.isSome = true →
        DRComponentInput D.L (E.split M).normalized.residual)
      (_dr' : DR22 (E.orderedA5 M D.L) (E.orderA5 M)
        (width (E.split M).normalized.residual)),
      let x := (E.originalWideOrderedSelector31 F M μ D.right law U
        (originalCFCommonCore31 D ex crossing unique) r).once ch nul r
      Polar.Contact x.f x.g ∧ E.ResidualContact F M := by
  letI : CharZero D.L := cfCommonCoefficientField_charZero31 D
  intro U cos dr dr'
  exact E.originalWideOrderedDescendsSamePacket31 F M μ D.right law U
    (originalCFCommonCore31 D ex crossing unique) r ch nul cos dr dr'

#print axioms originalCFCommonCore31
#print axioms originalWideOrderedDescendsCommonField31
end Equation
end HigherReconstruction.ResidueDual.Node.Chart
