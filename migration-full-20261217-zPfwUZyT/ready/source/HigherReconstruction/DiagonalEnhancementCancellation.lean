import HigherReconstruction.DiagonalEnhancementCharacter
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
variable (δ : DiagonalScalars C' N Q₀)
    (ρ : TwoRestriction C S₀ M (r₀.center ∘ δ.act))
set_option maxHeartbeats 1800000

include ρ in
theorem pull_coordinate (j : J₀) :
    ∃ z : Cocycle (twistOdd C.ad W.order W.weight) (-1),
      (source C.ad).bar.cls (-1) (z.atObj false) = coords C.ad M N hM hN j ∧
      (r₀.center (C'.acting j)).val ⟨C.twist W,C.contains S₀ W⟩ =
        onH (AdaptedPair.move C.hb (C.change W) (-1) (-1)) 0 (C.evalTwist W z) := by
  obtain ⟨β,hβ,gβ⟩ := δ.lifts j
  obtain ⟨z,hz,ez⟩ := ρ W β
  refine ⟨z,?_,?_⟩
  · apply ((comparison C.ad).equiv (-1)).injective
    rw [hz,coords,pull_spec,← hβ]
    exact congrArg (M.restrict (-1)) ((N.equ hN (-1)).symm_apply_apply β).symm
  · rw [← gβ]
    exact (ez true).trans (C.evaluateTrue S₀ W z)

include ρ hM hN in
theorem simultaneous_zero :
    ∃ V : Potential k T, ∀ i : J₀,
      (r₀.center (C'.acting i)).val ⟨C.twist V,C.contains S₀ V⟩ = 0 := by
  obtain ⟨V,h⟩ := C.actual_cancel C' M N hM hN
  refine ⟨V,fun i => ?_⟩
  obtain ⟨z,hz,ez⟩ := C.pull_coordinate C' M N hM hN S₀ r₀ V δ ρ i
  rw [ez,C.specialized_eval,hz,h,map_zero,map_zero]

#print axioms pull_coordinate
#print axioms simultaneous_zero
end Chart
end FirstJet
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
