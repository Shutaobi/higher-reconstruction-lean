import HigherReconstruction.DiagonalGraphSystem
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




/-- Input from Keller §§4.5,4.6 at one chart. The records spell
out which literal restrictions and which graph isomorphism are used.
There is no second chart and no comparison of its coordinates here. -/
structure KellerData (C : Chart T b) where
  ambient : Atlas.{u,v,ρ} C
  point : FullRestriction C ambient
  small : ReducedRestriction C
  pair : ∀ W, PairStep C ambient W
  compose : C.KellerComposition point small pair

namespace KellerData
variable {C} (A : KellerData.{u,v,ρ} C)
theorem natural : C.Along A.point.character A.small :=
  C.along A.point A.small A.pair A.compose
#print axioms natural
end KellerData

/-- The named graph comparisons, with no supplied map of centers,
no generator-action certificate, and no preselected Keller Lie
isomorphism across the charts. -/
theorem proposition25_keller
    (nF : PointRecovery.Corner.Normal a y w b)
    (nG : PointRecovery.Corner.Normal a' y' w' b')
    (G : Route C.geometry C'.geometry)
    (A : KellerData.{u,v,ρ} C) (A' : KellerData.{u,v,ρ} C')
    (S : Trail G A.ambient A'.ambient) :
    Zigzag (B.ordinaryP C.ad (fun _ => false)).algebra
      (B'.ordinaryP C'.ad (fun _ => false)).algebra := by
  have e := C.onGenerators_natural C' A.point A'.point S
  obtain ⟨W,hW⟩ := C.chosen_simultaneous C' e A.natural A'.natural
  exact C.primitive_of_zero C' B B' C.supported G W nF nG hW

#print axioms proposition25_keller
#check proposition25_keller
end Chart
end FirstJet
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
