import HigherReconstruction.DiagonalWalkDecode
import HigherReconstruction.DiagonalGraphAllWords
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
set_option maxHeartbeats 2500000
set_option maxRecDepth 6200


abbrev wholeFrame (b : I → P k I) :=
  Decoder (Pₛ.small.atCat (solo (ordinaryAlgebra b))) (fullValues b)
    ((fullSource b).bar.cycles (-1)) ((fullSource b).bar.cls (-1)) (fullFrame b).Taylor

abbrev smallFrame :=
  Decoder (Pₛ.small.atCat (solo (algebra C.ad))) C.smallValues
    ((source C.ad).bar.cycles (-1)) ((source C.ad).bar.cls (-1)) (frame C.ad).Taylor

theorem whole_total : Total C.wholeIn := fun _ _ => C.whole_full

def atGenerator : FullMap C.wholeIn C.whole_total
    (Pₛ.small.atCat (solo (ordinaryAlgebra b))) (Pₛ.large.atCat C.geometry) :=
  Pₛ.across (C:=solo (ordinaryAlgebra b)) (D:=C.geometry) C.wholeIn C.whole_total

/-- Keller §4.6 on the inclusion of the single ordinary generator. -/
def DenseInvariance : Prop :=
  (∀ x : Subtype C.thick, Cones.Thick (algebraMap k (R k I))
      (C.wholeIn.obj ()).val x.val) → (C.atGenerator Pₛ).run.Bij

def pathPoint (D : wholeFrame Pₛ b) (h : C.DenseInvariance Pₛ) :
    PointWords C (Pₛ.large.atCat C.geometry).loops where
  run := D.via (C.atGenerator Pₛ)
  rep x := D.image C.wholeIn C.whole_total x.down
  induces x := D.via_class (C.atGenerator Pₛ) x.down
  literal x := D.along C.wholeIn C.whole_total x.down
  bij _ hg := D.via_bij _ (h hg)

#print axioms atGenerator
#print axioms pathPoint
#check wholeFrame
#check smallFrame
end Chart
end FirstJet
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
