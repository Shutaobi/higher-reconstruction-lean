import HigherReconstruction.DiagonalGraphDecoded
import HigherReconstruction.DiagonalGraphPositive
import HigherReconstruction.DiagonalGraphLoops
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
namespace Chart
variable (C : Chart T b)
variable {J₀ : Type v} [Fintype J₀] [DecidableEq J₀] {U : Finset J₀}
variable {b' : J₀ → P k J₀} (C' : Chart U b')
open DiagonalBar.Crossing.Two (Cocycle)
set_option maxRecDepth 4500


open PointRecovery PointRecovery.Morita DiagonalPowerBoxes Hyper
open Characteristic.Upper (Endk Retract)
open PointRecovery.Morita.Hoch
universe ρ
universe w z
variable {J : Type w} {J' : Type z} [Fintype J] [Fintype J']
    {y w : J → I} {y' w' : J' → J₀} {a : Option I} {a' : Option J₀}
    (B : Blocks T b y w) (B' : Blocks U b' y' w')




/-- Input for the ordinary category generator: a literal restriction
on every word, and invertibility when the point is full and thickly
generating. The scalar restriction law is not a field. -/
structure PointWords (C : Chart T b) {A : Atlas.{u,v,ρ} C} (V : A.Loops) where
  run : Transfer A.groups (fullValues b)
  rep : A.Rep → (fullSource b).bar.cycles (-1)
  induces : ∀ x, run.run (-1) (A.classOf x) = (fullSource b).bar.cls (-1) (rep x)
  literal : ∀ x, Terms.Along (C.wholeIn.arrow.f () ())
    ((fullFrame b).Taylor (rep x)) (V.run x C.Kpoint)
  bij : (∀ n, Function.Bijective (C.wholeIn.push () () n)) →
    (∀ x : Subtype C.thick, Cones.Thick (algebraMap k (R k I))
      (C.wholeIn.obj ()).val x.val) → run.Bij

namespace PointWords
variable {C} {A : Atlas.{u,v,ρ} C} {V : A.Loops} (R : PointWords C V)

theorem ordinary (x : A.Rep) : C.fullHead (R.rep x) = (A.jet x).z C.Kpoint := by
  apply Subtype.ext
  rw [← C.ordinary_empty,← V.empty]
  exact R.literal x [] PUnit.unit

theorem central (h : V.StrictLift) (z : C.geometry.dg.Strict) :
    ∃ x : A.Rep, (A.jet x).z = z.z ∧ (fullSource b).bar.Strict (R.rep x) := by
  obtain ⟨x,hx,hz⟩ := h z
  refine ⟨x,hx,(fullFrame b).strict_Taylor _ ?_⟩
  intro d hd y
  apply (C.whole_full _).injective
  rw [map_zero]
  exact (R.literal x d y).trans (hz _ d hd _)

def full (h : V.StrictLift) : FullRestriction C A where
  run := R.run
  rep := R.rep
  induces := R.induces
  empty := R.ordinary
  strict := R.central h
  bij := R.bij

#print axioms ordinary
#print axioms central
#print axioms full
end PointWords
end Chart
end FirstJet
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
