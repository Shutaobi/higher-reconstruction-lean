import HigherReconstruction.DiagonalGraphSingleton
import HigherReconstruction.DiagonalDirectRecognition
import HigherReconstruction.DiagonalGraphStrict
import HigherReconstruction.DiagonalGraphTrail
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




abbrev Kpoint : C.geometry.Obj :=
  ⟨PointRecovery.point C.hb,C.supported.point⟩

/-- The actual one-object full subcategory on K, expressed in the
ordinary unfolded matrices. -/
def wholeIn : (Table.single (ordinaryAlgebra b)).Embedding C.geometry.dg :=
  Table.Embedding.singleAt C.Kpoint (ordinaryAlgebra b)
    (Differential.ordinaryIso C.hb).arrow (Differential.ordinaryIso C.hb).quasi

theorem whole_full (n : ℤ) : Function.Bijective (C.wholeIn.push () () n) :=
  ((Differential.ordinaryIso C.hb).eq n).bijective

/-- Restricting the genuinely smaller algebra to the same point. -/
def smallIn : (Table.single (algebra C.ad)).Embedding C.geometry.dg :=
  (Table.Embedding.singleAt (L:=Table.single (ordinaryAlgebra b)) ()
    (algebra C.ad) (incl C.ad) (incl_quasi C.ad)).combine C.wholeIn

def axis (i : I) : C.geometry.dg.Strict :=
  Table.Strict.scalar (algebraMap k (R k I)) C.thick (MvPowerSeries.X i)

omit [CharZero k] in
theorem axis_class (i : I) :
    (C.axis i).jet.center = C.acting i :=
  Table.Strict.scalar_center _ _ _

#print axioms whole_full
#print axioms smallIn
#print axioms axis_class
end Chart
end FirstJet
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
