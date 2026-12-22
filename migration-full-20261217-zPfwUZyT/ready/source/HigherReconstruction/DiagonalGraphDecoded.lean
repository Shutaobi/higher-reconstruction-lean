import HigherReconstruction.DiagonalGraphPack
import HigherReconstruction.DiagonalGraphMono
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




open PointRecovery.Morita.Terms (Inputs Output)
variable (W : Potential k T)
local notation "tt" => (deform C.ad W.order W.weight)
local notation "tw" => (twistOdd C.ad W.order W.weight)

/-- Identification on every monochrome loop, for both twists 0
and −1. Mixed arrows are not identified with these loops. -/
def colorAt (i : Bool) : Chain (algebra C.ad).c ((AdaptedPair.two tt).hom i i) where
  app _ := LinearMap.id
  comm _ x := Subtype.ext ((deform C.ad W.order W.weight).untwisted (if i then -1 else 0) x.property)

theorem at_false : C.colorAt W false = (C.colorIn W).arrow.f () () := rfl

theorem decoded_empty (x : (source C.ad).bar.cycles (-1)) :
    ((frame C.ad).Taylor x [] PUnit.unit).val = realize k T (x.val 1) := by
  rw [← frame_decode C.ad,(frame C.ad).Taylor_encode]
  simp only [Frame.letters,word_nil]
  rfl

theorem decoded_full (x : (fullSource b).bar.cycles (-1)) :
    ((fullFrame b).Taylor x [] PUnit.unit).val = realize k ∅ (x.val 1) := by
  rw [← full_decode (b:=b) ((fullFrame b).Taylor x [] PUnit.unit),(fullFrame b).Taylor_encode]
  simp only [Frame.letters,word_nil]
  rfl

theorem ordinary_empty (x : (fullSource b).bar.cycles (-1)) :
    C.wholeIn.push () () 0 ((fullFrame b).Taylor x [] PUnit.unit) = (C.fullHead x).val :=
  congrArg (C.wholeIn.push () () 0) (Subtype.ext (decoded_full x))

theorem pair_empty (x : Cocycle tw (-1)) (i : Bool) :
    (C.colorAt W i).app 0 ((frame C.ad).Taylor (x.atObj i) [] PUnit.unit) =
      (C.twoHead W x i).val :=
  Subtype.ext (C.decoded_empty (x.atObj i))

#print axioms at_false
#print axioms ordinary_empty
#print axioms pair_empty
end Chart
end FirstJet
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
