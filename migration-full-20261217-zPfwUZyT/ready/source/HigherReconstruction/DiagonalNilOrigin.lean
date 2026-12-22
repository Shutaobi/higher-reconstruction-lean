import HigherReconstruction.DiagonalNilEvaluate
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
open GeneratorAction Keller
open Keller.Restriction
universe c d
variable {D₀ : Type c} [CategoryTheory.Category.{d} D₀] [CategoryTheory.Preadditive D₀]
  {D : Triangles D₀} {X Y : D₀} {A : Ambient k D}
  {b' : J₀ → P k J₀} (C' : Chart U b') (M : Restriction A b X) (N : Restriction A b' Y)
  (hM : Keller46 M) (hN : Keller46 N)
open DiagonalBar.Crossing.Two (Cocycle)
set_option maxRecDepth 4500


open PointRecovery PointRecovery.Morita DiagonalPowerBoxes Hyper
open Characteristic.Upper (Endk Retract)
universe w z
variable {J : Type w} {J' : Type z} [Fintype J] [Fintype J']
    {y w : J → I} {y' w' : J' → J₀} {a : Option I} {a' : Option J₀}
    (B : Blocks T b y w) (B' : Blocks U b' y' w')




variable (W : Potential k T)
local notation "tt" => (deform C.ad W.order W.weight)
local notation "tw" => (twistOdd C.ad W.order W.weight)
local notation "F₀" => (supportedPair C (supported C) W)
local notation "L₀" => (Table.atLabel (AdaptedPair.two tt) false)
set_option maxHeartbeats 1900000

/-- The untwisted residue of any representative of a nilpotent
component is nilpotent. Both the multiplicativity and the full
faithfulness used here have already been proved in matrix coordinates. -/
theorem pair_nil (z : Cocycle tw (-1)) (x : C.geometry.dg.Center)
    (h : IsNilpotent (x.asRing ((F₀).obj false)))
    (e : x.val ((F₀).obj false) = (F₀).mapH false false (C.evaluateTwo W z false)) :
    IsNilpotent (C.val (-1) ((source C.ad).bar.cls (-1) (z.atObj false))) := by
  have a : ((F₀).restrictCenter x).val false = C.evaluateTwo W z false := by
    apply ((F₀).mapH false false).injective
    rw [(F₀).on_image]
    exact e
  have b : ((F₀).restrictCenter x).asRing false =
      (show H0 L₀ from C.evaluateTwo W z false) := a
  have c := (F₀).preservesNil x false h
  rw [b] at c
  rw [← C.atPairZero_of]
  exact c.map (C.atPairZero W)

#print axioms pair_nil
end Chart
end FirstJet
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
