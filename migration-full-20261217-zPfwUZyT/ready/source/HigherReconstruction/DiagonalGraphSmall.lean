import HigherReconstruction.DiagonalGraphEmbedding
import HigherReconstruction.DiagonalGraphRecognition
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




open Table.Graph
variable (W : Potential k T)

/-- The one-object quasi-equivalence B₀ → B. -/
def smallArrow : (Table.single (algebra C.ad)).Embedding (Table.single (ordinaryAlgebra b)) :=
  Table.Embedding.singleAt () (algebra C.ad) (incl C.ad) (incl_quasi C.ad)

def smallEquivalence :
    QuasiEquivalence (⟨Unit,Table.single (algebra C.ad)⟩ : PointRecovery.Morita.Category.{u,max u v,0} k)
      ⟨Unit,Table.single (ordinaryAlgebra b)⟩ where
  toEmbedding := C.smallArrow
  dense _ := ⟨(),⟨Table.Match.refl _ _⟩⟩

/-- Restriction from the graph of the adapted pair to the graph of
the one-object ordinary matrix inclusion. On mixed arrows this uses
the actual isomorphism at the zero twist. -/
def graphSquare :
    (glue C.smallArrow).Embedding (glue (C.supportedPair C.supported W)) :=
  Table.Graph.compare (F:=C.smallArrow) (G:=C.supportedPair C.supported W)
    (A:=C.colorIn W) (B:=C.wholeIn) (C.agreement W)
    (fun _ _ => C.color_full W) (fun _ _ => C.whole_full)

theorem graph_full (x y : Unit ⊕ Unit) (n : ℤ) :
    Function.Bijective ((C.graphSquare W).push x y n) :=
  edge_bij (F:=C.smallArrow) (G:=C.supportedPair C.supported W)
    (A:=C.colorIn W) (B:=C.wholeIn) (C.agreement W)
    (fun _ _ => C.color_full W) (fun _ _ => C.whole_full) _ _ _

theorem graph_left (n : ℤ) (x : (algebra C.ad).c.X n) :
    (C.graphSquare W).push (.inl ()) (.inl ()) n x =
      (C.colorIn W).push () () n x := rfl

theorem graph_right (n : ℤ) (x : (ordinaryAlgebra b).c.X n) :
    (C.graphSquare W).push (.inr ()) (.inr ()) n x = C.wholeIn.push () () n x := rfl

#print axioms smallEquivalence
#print axioms graph_full
#print axioms graph_left
#print axioms graph_right
end Chart
end FirstJet
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
