import HigherReconstruction.DiagonalEnhancementKeller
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




variable {P₀ : C.SpaceOf → Prop} {Q₀ : C'.SpaceOf → Prop}
    (S₀ : C.Support P₀) (r₀ : Route (C.context P₀) (C'.context Q₀))
    (W : Potential k T)

/-- External Hochschild package at the *target* enhancement: restriction
to its finite framed model and evaluation of the strict degree-zero
central scalar classes. This says nothing about the source enhancement. -/
structure DiagonalScalars (C' : Chart U b') (N : Restriction A b' Y) (Q₀ : C'.SpaceOf → Prop) where
  act : A.HH (-1) → (C'.context Q₀).dg.Center
  lifts : ∀ i : J₀, ∃ x : A.HH (-1),
    N.restrict (-1) x = Vector.z b' i ∧ act x = C'.acting i

/-- The remaining restriction theorem on this actual quasi-fully-faithful
dg embedding. Restrict the pullback of every HH⁰ class, using the same
point restriction M as for Keller's generator comparison. Both colors
must agree with the action of the diagonal. No condition on annihilation,
nilpotence, existence of images, summands, or target representatives. -/
def TwoRestriction (C : Chart T b) {P₀ : C.SpaceOf → Prop} (S₀ : C.Support P₀) (M : Restriction A b X)
    (pullback : A.HH (-1) → (C.context P₀).dg.Center) : Prop :=
  ∀ (W : Potential k T) (β : A.HH (-1)),
    ∃ z : Cocycle (twistOdd C.ad W.order W.weight) (-1),
      (comparison C.ad).equiv (-1) ((source C.ad).bar.cls (-1) (z.atObj false)) =
        M.restrict (-1) β ∧
      ∀ i : Bool, (pullback β).val ((C.supportedPair S₀ W).obj i) =
        (C.supportedPair S₀ W).mapH i i (C.evaluateTwo W z i)

#print axioms TwoRestriction
#check DiagonalScalars
#check TwoRestriction
end Chart
end FirstJet
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
