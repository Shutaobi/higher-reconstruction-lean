import HigherReconstruction.DiagonalCrossPoint
import HigherReconstruction.DiagonalJetFiber
import HigherReconstruction.HHBarCharGaugeMatrix

/-!
# Arbitrary specialized cocycles on K ⊔ K_{−W}, not just relative extensions
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone DiagonalRegularCoefficients
open BarTriangular BarCoderivation BarDesuspension HHBarMap
open DiagonalBar (Frame)
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I} {T : Finset I} {F : P k I} {p q : ℤ}
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 125000
open FormalCoordinateErasure FormalSeriesPartial
namespace FirstJet
variable {m n : ℕ} {s : ℤ} {u v : End k I}
local notation "Ef" => Point.E (omitted0 k T)
local notation "em" => omitted0 k T
open DiagonalBar (Co symbol)
open DiagonalBar.Ordered (exacts insert_symbol homotopy_exact)
variable [CharZero k] {x y : L k T} {r t : ℤ} {f : Co k (Index k T)}
open Family
open DiagonalBar.Crossing.Two (Cocycle)
namespace Chart
variable (C : Chart T b)
set_option maxRecDepth 4500
variable (W : Potential k T)
local notation "tw" => (twistOdd C.ad W.order W.weight)
local notation "tt" => (deform C.ad W.order W.weight)

theorem specialized_chi (z : Cocycle tw (-1)) :
    (source C.ad).bar.chi (-1) ((source C.ad).bar.cls (-1) (z.atObj true)) =
      (source C.ad).bar.chi (-1) (C.transform W (-1) ((source C.ad).bar.cls (-1) (z.atObj false))) := by
  obtain ⟨G⟩ := gauge_exists C.ad W.order W.weight
  obtain ⟨y,h,e⟩ := G.formula (z.atObj false) (-1)
  rw [z.chi (G.lift (-1)) y e,h,transform_eq]
  rfl

def evalTwist (z : Cocycle tw (-1)) : DiagonalClasses.H ((tt).full (-1) (-1)) 0 :=
  DiagonalClasses.cls ((tt).full (-1) (-1)) (-1+1)
    (atMatrix tt C.ad (-1) ((source C.ad).bar.empty (-1) (z.atObj true)))

theorem specialized_eval (z : Cocycle tw (-1)) :
    C.evalTwist W z =
      atTwist tt C.ad (-1) (-1)
        ((source C.ad).bar.chi (-1) (C.transform W (-1) ((source C.ad).bar.cls (-1) (z.atObj false)))) := by
  rw [evalTwist,← atTwist_cls, C.specialized_chi W z]

theorem specialized_null (z : Cocycle tw (-1))
    (h : (source C.ad).bar.chi (-1) (C.transform W (-1) ((source C.ad).bar.cls (-1) (z.atObj false))) = 0) :
    ∃ H : ordinary k I, wt (-1) H ∧ (tt).df (-1) (-1) H =
      realize k T ((source C.ad).bar.empty (-1) (z.atObj true)).val := by
  have e := C.specialized_eval W z
  rw [h,map_zero] at e
  unfold evalTwist at e
  obtain ⟨a,r⟩ := zero_boundary e
  exact ⟨a.val,a.property,congrArg Subtype.val r⟩

#print axioms specialized_chi
#print axioms specialized_eval
#print axioms specialized_null
end Chart
end FirstJet
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
