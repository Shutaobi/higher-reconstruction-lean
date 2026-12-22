import HigherReconstruction.DiagonalDirectKeller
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




/-- Evaluation of HH⁰ on the actual framed point category. Nothing
about a second category or a transported class occurs in this input. -/
structure Character (C : Chart T b) where
  act : (fullSource b).bar.HH (-1) → C.geometry.dg.Center
  scalar : ∀ i : I, act (Vector.z b i) = C.acting i

/-- Compatibility of restriction to a full two-color subcategory with
the one-color inclusion and its two diagonal evaluations. -/
def PairNatural (Γ : Character C) : Prop :=
  ∀ (W : Potential k T) (x : (fullSource b).bar.HH (-1)),
    ∃ z : Cocycle (twistOdd C.ad W.order W.weight) (-1),
      (comparison C.ad).equiv (-1) ((source C.ad).bar.cls (-1) (z.atObj false)) = x ∧
      ∀ i : Bool, (Γ.act x).val ((C.supportedPair C.supported W).obj i) =
        (C.supportedPair C.supported W).mapH i i (C.evaluateTwo W z i)

/-- The single compatibility square of the point-to-point Morita
comparison with the diagonal. Its lower arrow is computed from G. -/
def CenterNatural (G : Route C.geometry C'.geometry) (E : KellerArrow b b')
    (Γ : Character C) (Γ' : Character C') : Prop :=
  ∀ x, Γ.act (E.op (-1) x) = G.center (Γ'.act x)

variable {G : Route C.geometry C'.geometry} {E : KellerArrow b b'}
  {Γ : Character C} {Γ' : Character C'}

theorem CenterNatural.rev (h : C.CenterNatural C' G E Γ Γ') :
    C'.CenterNatural C G.symm E.rev Γ' Γ := by
  intro x
  apply G.center.injective
  change _ = G.center (G.center.symm (Γ.act x))
  rw [Equiv.apply_symm_apply,← h]
  exact congrArg Γ.act ((E.op (-1)).apply_symm_apply x)

#print axioms PairNatural
#print axioms CenterNatural.rev
#check Character
#check PairNatural
end Chart
end FirstJet
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
