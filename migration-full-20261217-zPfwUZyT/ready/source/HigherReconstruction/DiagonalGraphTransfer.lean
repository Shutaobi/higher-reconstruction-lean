import HigherReconstruction.DiagonalGraphFull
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




def asArrow (f : Transfer (fullValues b') (fullValues b)) (h : f.Bij) :
    KellerArrow b b' where
  op p := f.equiv h p
  bracket := f.bracket
  unit := f.one

variable {𝒜 : Atlas.{u,v,ρ} C} {ℬ : Atlas.{u,v,ρ} C'}
    (R : FullRestriction C 𝒜) (R' : FullRestriction C' ℬ)
    {G : Route C.geometry C'.geometry} (S : Trail G 𝒜 ℬ)

/-- Pull target matrix classes back along the same graph zigzag used
by G.center. This is contravariant; the target inclusion is inverted. -/
def onGenerators : KellerArrow b b' :=
  asArrow ((R'.lift.thenMap S.result.op).thenMap R.run)
    (Transfer.bij_comp (Transfer.bij_comp R'.lift_bij S.result.bij) R.bijective)

theorem onGenerators_natural :
    C.CenterNatural C' G (C.onGenerators C' R R' S) R.character R'.character := by
  intro x
  change 𝒜.act ((R.run.inv R.bijective).run (-1)
    (R.run.run (-1) (S.result.op.run (-1) (R'.lift.run (-1) x)))) =
      G.center (ℬ.act (R'.lift.run (-1) x))
  rw [R.run.inv_after]
  exact S.result.center _

#print axioms asArrow
#print axioms onGenerators
#print axioms onGenerators_natural
end Chart
end FirstJet
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
