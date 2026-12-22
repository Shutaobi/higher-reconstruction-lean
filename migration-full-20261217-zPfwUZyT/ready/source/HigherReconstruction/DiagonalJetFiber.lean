import HigherReconstruction.DiagonalJetTwist
import HigherReconstruction.HHBarCharLemma24

/-!
# Actual characteristic on the twisted object, and genuine null-homotopies
These assertions hold for every extension; the relative surjectivity theorem
is required only for existence of an extension.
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
open DiagonalBar.Prism
open Family
namespace Chart
variable (C : Chart T b)
set_option maxRecDepth 4500
variable (W : Potential k T)
local notation "tw" => (twistOdd C.ad W.order W.weight)
local notation "tt" => (deform C.ad W.order W.weight)

theorem fiber_class (z : Relative tw p) (x : (source C.ad).bar.HH p) (e : Extends z x) :
    DiagonalClasses.cls ((tt).full (-1) (-1)) (p+1)
        (atMatrix tt C.ad (-1) ((source C.ad).bar.empty p (fiber z true (-1)))) =
      atTwist tt C.ad (-1) p ((source C.ad).bar.chi p (C.transform W p x)) := by
  rw [evaluation C.ad W.order W.weight z x e,transform_eq]
  rfl

theorem fiber_zero (z : Relative tw p) (x : (source C.ad).bar.HH p) (e : Extends z x)
    (h : (source C.ad).bar.chi p (C.transform W p x) = 0) :
    DiagonalClasses.cls ((tt).full (-1) (-1)) (p+1)
        (atMatrix tt C.ad (-1) ((source C.ad).bar.empty p (fiber z true (-1)))) = 0 := by
  rw [C.fiber_class W z x e,h,map_zero]

omit [CharZero k] in
theorem zero_boundary {D : Cochain.{u,max u v} k} {x : DiagonalClasses.cycles D (p+1)}
    (h : DiagonalClasses.cls D (p+1) x = 0) : ∃ a, D.d p a = x.val := by
  apply (DiagonalEnriched.boundary_at _).mp
  have t : x ∈ DiagonalClasses.exacts D (p+1) := (Submodule.Quotient.mk_eq_zero _).mp h
  exact t

theorem fiber_null (z : Relative tw (-1)) (x : (source C.ad).bar.HH (-1)) (e : Extends z x)
    (h : (source C.ad).bar.chi (-1) (C.transform W (-1) x) = 0) :
    ∃ H : ordinary k I, wt (-1) H ∧ (tt).df (-1) (-1) H =
      realize k T ((source C.ad).bar.empty (-1) (fiber z true (-1))).val := by
  obtain ⟨a,r⟩ := zero_boundary (C.fiber_zero W z x e h)
  exact ⟨a.val,a.property,congrArg Subtype.val r⟩

#print axioms fiber_class
#print axioms fiber_zero
#print axioms fiber_null
end Chart
end FirstJet
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
