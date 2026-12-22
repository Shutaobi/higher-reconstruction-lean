import HigherReconstruction.DiagonalNilOrigin
import HigherReconstruction.DiagonalDirectTable
import HigherReconstruction.DiagonalDirectCharacter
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




variable {G : Route C.geometry C'.geometry} {E : KellerArrow b b'}
  {Γ : Character C} {Γ' : Character C'}
  (h : C.CenterNatural C' G E Γ Γ') (d : C.PairNatural Γ) (d' : C'.PairNatural Γ')
set_option maxHeartbeats 2300000

include h d in
theorem direct_evaluation (W : Potential k T) (j : J₀) :
    ∃ z : Cocycle (twistOdd C.ad W.order W.weight) (-1),
      (source C.ad).bar.cls (-1) (z.atObj false) = E.coordinate C j ∧
      ∀ i : Bool, (G.center (C'.acting j)).val ((C.supportedPair C.supported W).obj i) =
        (C.supportedPair C.supported W).mapH i i (C.evaluateTwo W z i) := by
  obtain ⟨z,hz,ez⟩ := d W (E.op (-1) (Vector.z b' j))
  refine ⟨z,?_,?_⟩
  · apply ((comparison C.ad).equiv (-1)).injective
    rw [hz,KellerArrow.coordinate,E.spec]
  · rw [h,Γ'.scalar] at ez
    exact ez

/- Recover the missing augmentation argument intrinsically. In
particular, there is no local-HH-ring premise and no premise about
the characteristic ideal. -/
include h d in
theorem direct_nil (j : J₀) : IsNilpotent (C.val (-1) (E.coordinate C j)) := by
  obtain ⟨z,hz,ez⟩ := C.direct_evaluation C' h d 0 j
  rw [← hz]
  exact C.pair_nil 0 z (G.center (C'.acting j)) (C.nil_pull C' G _ j) (ez false)

#print axioms direct_evaluation
#print axioms direct_nil
end Chart
end FirstJet
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
