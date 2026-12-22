import HigherReconstruction.DiagonalWalkPoint

/-!
Read the particular strict walk cocycle X_i * id on the actual target
probe geometry, before taking its class. Its original generator
restriction and its value on each actual probe use the same cocycle.
This does not compare the legacy abstract Keller.Ambient.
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




open Table.Graph Table.Walk

variable (Pₛ : Panels.{u,max u v,(max u v)+1} k)
set_option maxHeartbeats 2100000
set_option maxRecDepth 6200

theorem literal_axis_restrict (D : wholeFrame Pₛ b) (h : C.DenseInvariance Pₛ) (i : I) :
    (C.pathPoint Pₛ D h).run.run (-1)
      ((Pₛ.large.atCat C.geometry).cls (Cycle.fromCenter (C.axis i))) =
      Vector.z b i := by
  let R := C.pathPoint Pₛ D h
  let x : (Pₛ.large.atCat C.geometry).reading.Rep := ⟨Cycle.fromCenter (C.axis i)⟩
  have e : R.rep x = Vector.axisCycle b i := by
    apply C.fullHead_injective
    · apply (fullFrame b).strict_Taylor
      intro d hd y
      apply (C.whole_full _).injective
      rw [map_zero]
      exact (R.literal x d y).trans (Cycle.central_positive (C.axis i) C.Kpoint d hd _)
    · exact ⟨_,rfl⟩
    · calc
        C.fullHead (R.rep x) = (Cycle.fromCenter (C.axis i)).jet.z C.Kpoint := R.ordinary x
        _ = (C.axis i).z C.Kpoint := congrFun (Cycle.central_head (C.axis i)) C.Kpoint
        _ = C.fullHead (Vector.axisCycle b i) := (C.fullHead_axis i).symm
  have he := R.induces x
  rw [e] at he
  exact he

omit [CharZero k] in
theorem literal_axis_value (i : I) (y : C.geometry.Obj) :
    ((Pₛ.large.atCat C.geometry).reading.act
      ((Pₛ.large.atCat C.geometry).cls (Cycle.fromCenter (C.axis i)))).val y =
      (C.acting i).val y := by
  let A := Pₛ.large.atCat C.geometry
  let x : A.reading.Rep := ⟨Cycle.fromCenter (C.axis i)⟩
  have e := A.reading.value x y
  change _ = Table.degreeZero ((Cycle.fromCenter (C.axis i)).jet.z y) at e
  rw [Cycle.central_head] at e
  exact e

omit [CharZero k] in
theorem literal_axis_natural (G : Route C.geometry C'.geometry) (i : J₀) :
    (Pₛ.large.atCat C.geometry).reading.act
      ((Pₛ.large.trace G).result.op.run (-1)
        ((Pₛ.large.atCat C'.geometry).cls (Cycle.fromCenter (C'.axis i)))) =
      G.center (C'.acting i) := by
  rw [Theory.action]
  apply congrArg (G.center)
  apply Table.Center.ext
  intro y
  exact C'.literal_axis_value Pₛ i y

#print axioms literal_axis_restrict
#print axioms literal_axis_value
#print axioms literal_axis_natural

end Chart
end FirstJet
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
