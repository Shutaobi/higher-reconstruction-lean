import HigherReconstruction.DiagonalDirectPull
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

def directSystem (h : C.CenterNatural C' G E Γ Γ') (d : C.PairNatural Γ) : C.System U where
  z := E.coordinate C
  v := E.speed C C'
  commute := E.commutes C
  dual := E.duality C C'
  nil := C.direct_nil C' h d

include h d d' in
theorem direct_dimension : Fintype.card U = Fintype.card T :=
  le_antisymm (C.directSystem C' h d).rank (C'.directSystem C (h.rev C C') d').rank

include h d d' in
theorem direct_simultaneous_zero :
    ∃ W : Potential k T, ∀ i : J₀,
      (G.center (C'.acting i)).val ⟨C.twist W,C.contains C.supported W⟩ = 0 := by
  obtain ⟨W,hw⟩ := (C.directSystem C' h d).cancel (C.direct_dimension C' h d d')
  change ∀ j, (source C.ad).bar.chi (-1) (C.transform W (-1) (E.coordinate C j)) = 0 at hw
  refine ⟨W,fun i => ?_⟩
  obtain ⟨z,hz,ez⟩ := C.direct_evaluation C' h d W i
  have e := (ez true).trans (C.evaluateTrue C.supported W z)
  rw [C.specialized_eval,hz,hw,map_zero,map_zero] at e
  exact e

#print axioms directSystem
#print axioms direct_dimension
#print axioms direct_simultaneous_zero
end Chart
end FirstJet
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
