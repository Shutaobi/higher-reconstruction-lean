import HigherReconstruction.DiagonalGraphChosen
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




variable {G : Route C.geometry C'.geometry} {E : KellerArrow b b'} {Γ : Character C}
    {Γ' : Character C'} {D : ReducedRestriction C} {D' : ReducedRestriction C'}
    (h : C.CenterNatural C' G E Γ Γ') (d : C.Along Γ D) (d' : C'.Along Γ' D')
set_option maxHeartbeats 1700000

include h d in
theorem chosen_nil (j : J₀) :
    IsNilpotent (C.val (-1) ((D.adjust E).coordinate C j)) := by
  obtain ⟨z,hz,ez⟩ := C.chosen_evaluation C' h d 0 j
  rw [← hz]
  exact C.pair_nil 0 z (G.center (C'.acting j)) (C.nil_pull C' G _ j) (ez false)

def chosenSystem (h : C.CenterNatural C' G E Γ Γ') (d : C.Along Γ D) : C.System U where
  z := (D.adjust E).coordinate C
  v := (D.adjust E).speed C C'
  commute := (D.adjust E).commutes C
  dual := (D.adjust E).duality C C'
  nil := C.chosen_nil C' h d

include h d d' in
theorem chosen_dimension : Fintype.card U = Fintype.card T :=
  le_antisymm (C.chosenSystem C' h d).rank (C'.chosenSystem C (h.rev C C') d').rank

include h d d' in
theorem chosen_simultaneous :
    ∃ W : Potential k T, ∀ i : J₀,
      (G.center (C'.acting i)).val ⟨C.twist W,C.contains C.supported W⟩ = 0 := by
  obtain ⟨W,hw⟩ := (C.chosenSystem C' h d).cancel (C.chosen_dimension C' h d d')
  change ∀ j, (source C.ad).bar.chi (-1)
    (C.transform W (-1) ((D.adjust E).coordinate C j)) = 0 at hw
  refine ⟨W,fun i => ?_⟩
  obtain ⟨z,hz,ez⟩ := C.chosen_evaluation C' h d W i
  have e := (ez true).trans (C.evaluateTrue C.supported W z)
  rw [C.specialized_eval,hz,hw,map_zero,map_zero] at e
  exact e

#print axioms chosen_nil
#print axioms chosen_dimension
#print axioms chosen_simultaneous
end Chart
end FirstJet
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
