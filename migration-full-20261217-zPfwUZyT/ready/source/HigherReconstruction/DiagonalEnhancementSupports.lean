import HigherReconstruction.DiagonalFibreRecognition
import HigherReconstruction.DiagonalEnhancementScalar
import HigherReconstruction.DiagonalEnhancementPull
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




abbrev SpaceOf := Probe (R k I) (curvature C.F)
abbrev context (P₀ : C.SpaceOf → Prop) := Morita.framed (algebraMap k (R k I)) P₀
/-- Minimal support rules used in the comparison. We separate membership
of the stabilized point, closure under strict splittings and specialization
of a finite cell construction from the equivalence of enhanced categories. -/
structure Support (C : Chart T b) (P₀ : C.SpaceOf → Prop) : Prop where
  point : P₀ (PointRecovery.point C.hb)
  retract : ∀ {V U : C.SpaceOf}, Retract V U → P₀ U → P₀ V
  fibre : ∀ W : Potential k T, C.Generated W → P₀ (C.twist W)

variable {P₀ : C.SpaceOf → Prop} {Q₀ : C'.SpaceOf → Prop}
    (S₀ : C.Support P₀) (r₀ : Route (C.context P₀) (C'.context Q₀))

def acting (i : I) : (C.context P₀).dg.Center :=
  Morita.scalar (algebraMap k (R k I)) P₀ (MvPowerSeries.X i)

include S₀ in
theorem contains (W : Potential k T) : P₀ (C.twist W) :=
  S₀.fibre W (C.generated W)

omit [CharZero k] in
theorem carried_small (V : Subtype P₀)
    (h : ∀ i : J₀, (r₀.center (C'.acting i)).val V = 0) :
    ∃ Y₀ : Subtype Q₀, r₀.carries V Y₀ ∧ Retracts Y₀.val (PointRecovery.point C'.hb) := by
  obtain ⟨Y₀,hY⟩ := r₀.total.1 V
  refine ⟨Y₀,hY,PointRecovery.Fibre.retract C'.hb Y₀.val C'.clean.2 ?_⟩
  exact Morita.nulls Q₀ Y₀ (fun i => (r₀.center_zero _ hY).mp (h i))

#print axioms acting
#print axioms carried_small
end Chart
end FirstJet
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
